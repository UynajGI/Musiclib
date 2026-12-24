from fractions import Fraction
from io import BytesIO
from xml.etree import ElementTree as ET
from zipfile import ZipFile

from .structure_dcml import NATURAL


def root(data, compressed):
    member = None
    if compressed:
        with ZipFile(BytesIO(data)) as archive:
            manifest = ET.fromstring(archive.read('META-INF/container.xml'))
            files = manifest.findall('.//{*}rootfile')
            if not files:
                raise ValueError('missing MusicXML rootfile')
            member = files[0].attrib['full-path']
            data = archive.read(member)
    score = ET.fromstring(data)
    for element in score.iter():
        element.tag = element.tag.rsplit('}', 1)[-1]
    if score.tag != 'score-partwise':
        raise ValueError('expected score-partwise MusicXML')
    return score, member


def pitch(note, losses):
    node = note.find('pitch')
    if node is None:
        if note.find('rest') is None:
            losses.append('unpitched')
        return None, None
    if note.find('rest') is not None:
        raise ValueError('simultaneous pitch and rest')
    step = node.findtext('step')
    octave = int(node.findtext('octave'))
    alter = Fraction(node.findtext('alter', '0'))
    midi = 12*(octave+1)+NATURAL[step]+alter
    if alter.denominator != 1:
        losses.append('microtone')
    return (dict(letter=step, octave=octave, alter=int(alter) if alter.denominator == 1 else str(alter)),
            int(midi) if midi.denominator == 1 else str(midi))


def tie(note, losses):
    sound = {mark.get('type') for mark in note.findall('tie')}
    marks = {mark.get('type') for mark in note.findall('notations/tied')}
    if 'continue' in marks:
        marks = (marks-{'continue'}) | {'start', 'stop'}
    if sound and marks and sound != marks:
        losses.append('conflicting_tie')
    types = sound or marks
    if types-{'start', 'stop'}:
        losses.append('unsupported_tie')
    if types == {'start', 'stop'}:
        return 'continue'
    return next(iter(types)) if len(types) == 1 else None


def meter(node):
    beats, units = node.findall('beats'), node.findall('beat-type')
    if not beats or len(beats) != len(units):
        return None
    return '+'.join(f'{b.text}/{u.text}' for b, u in zip(beats, units, strict=True))


def attributes(node, state, cursor, losses):
    if node.find('divisions') is not None:
        state['divisions'] = Fraction(node.findtext('divisions'))
        if state['divisions'] <= 0:
            raise ValueError('nonpositive divisions')
    for time in node.findall('time'):
        if cursor:
            losses.append('mid_measure_meter')
        if time.get('number'):
            losses.append('staff_meter')
        state['meter'] = meter(time)
    for change in node.findall('transpose'):
        staff = change.get('number')
        if staff is None:
            state['transpose'].clear()
        state['transpose'][staff] = dict(chromatic=change.findtext('chromatic'),
                                         diatonic=change.findtext('diatonic'),
                                         octave_change=change.findtext('octave-change', '0'),
                                         double=change.find('double') is not None)


def duration(node, divisions):
    if node.find('grace') is not None:
        return Fraction(0)
    if divisions is None:
        raise ValueError('missing MusicXML divisions')
    width = Fraction(node.findtext('duration'))/divisions
    if width <= 0:
        raise ValueError('nonpositive MusicXML duration')
    return width


def event(node, state, bar, index, onset, width):
    losses = []
    part = bar['part']
    staff, voice = node.findtext('staff', '1'), node.findtext('voice', '1')
    if not staff or not voice:
        losses.append('missing_voice')
    instruments = state['instruments']
    ids = [i.attrib['id'] for i in node.findall('instrument')]
    if len(ids) > 1:
        losses.append('multiple_instruments')
    instrument = ids[0] if ids else next(iter(instruments)) if len(instruments) == 1 else None
    if instrument is not None and instrument not in instruments:
        losses.append('unknown_instrument')
    transpose = state['transpose'].get(staff, state['transpose'].get(None))
    spelled, midi = pitch(node, losses)
    sounding = midi
    if transpose and midi is not None:
        shift = Fraction(transpose['chromatic'])+12*int(transpose['octave_change'])
        if shift or transpose['double'] or int(transpose['diatonic'] or '0'):
            losses.append('transposition')
        value = Fraction(midi)+shift
        sounding = int(value) if value.denominator == 1 else str(value)
    source = dict(part=part, mc=bar['mc'], measure=bar['measure'], child=index, xml_id=node.get('id'),
                  divisions=str(state['divisions']) if state['divisions'] is not None else None,
                  duration=node.findtext('duration'), chord=node.find('chord') is not None,
                  staff=node.findtext('staff'), voice=node.findtext('voice'), instruments=ids,
                  marks=[ET.tostring(mark, encoding='unicode').strip() for mark in node
                         if mark.tag in {'grace', 'cue', 'tie', 'rest', 'unpitched', 'accidental', 'time-modification'}],
                  tied=[mark.attrib for mark in node.findall('notations/tied')])
    return dict(part=part, staff=staff, voice=voice, instrument=instrument, mc=bar['mc'], measure=bar['measure'],
                quarterbeats=str(Fraction(bar['quarterbeats'])+onset), duration_qb=str(width), beat_offset=str(onset),
                midi=midi, pitch=spelled, sounding_midi=sounding, transpose=transpose,
                rest=node.find('rest') is not None, grace=node.find('grace') is not None,
                cue=node.find('cue') is not None, chord=source['chord'], tie=tie(node, losses),
                source_id=f"{part}:{bar['mc']}:{index}", source=source, losses=losses)


def measure(node, part, mc, state, events, marks):
    cursor = width = Fraction(0)
    previous = None
    bar = dict(part=part, mc=mc, measure=node.attrib['number'], quarterbeats=str(state['offset']),
               pickup=mc == 1 and (node.get('implicit') == 'yes' or node.get('number') == '0'),
               source=dict(attributes=node.attrib), losses=[])
    for index, child in enumerate(node, 1):
        if child.tag in ('attributes', 'barline', 'backup', 'forward'):
            marks.append(dict(part=part, mc=mc, child=index, beat_offset=str(cursor), kind=child.tag,
                              xml=ET.tostring(child, encoding='unicode').strip()))
        if child.tag == 'attributes':
            attributes(child, state, cursor, bar['losses'])
            previous = None
        elif child.tag == 'barline':
            bar['losses'].extend(mark.tag for mark in child if mark.tag in {'repeat', 'ending'})
            previous = None
        elif child.tag in ('backup', 'forward'):
            delta = duration(child, state['divisions'])
            cursor += delta if child.tag == 'forward' else -delta
            if cursor < 0:
                raise ValueError('backup before measure start')
            width = max(cursor, width)
            previous = None
        elif child.tag == 'note':
            delta = duration(child, state['divisions'])
            chord = child.find('chord') is not None
            if chord and previous is None:
                raise ValueError('orphan chord')
            onset = Fraction(previous['beat_offset']) if chord else cursor
            current = event(child, state, bar, index, onset, delta)
            if chord:
                if (previous['rest'] or current['rest'] or previous['voice'] != current['voice']
                        or previous['grace'] != current['grace'] or delta > Fraction(previous['duration_qb'])):
                    raise ValueError('inconsistent MusicXML chord')
                previous['chord'] = True
            else:
                previous = current
                cursor += delta
            events.append(current)
            width = max(width, cursor, onset+delta)
    bar.update(duration_qb=str(width), meter=state['meter'])
    state['offset'] += width
    return bar


def read(path, data):
    score, member = root(data, path.suffix.lower() == '.mxl')
    parts = {}
    for part in score.findall('part-list/score-part'):
        name = part.findtext('part-name')
        instruments = {item.attrib['id']: item.findtext('instrument-name') for item in part.findall('score-instrument')}
        parts[part.attrib['id']] = dict(name=name, instruments=instruments)
    events, measures, marks = [], [], []
    seen = set()
    for part in score.findall('part'):
        key = part.attrib['id']
        if key in seen:
            raise ValueError('duplicate MusicXML part')
        seen.add(key)
        state = dict(divisions=None, meter=None, transpose={}, offset=Fraction(0),
                     instruments=parts.get(key, {}).get('instruments', {}))
        for mc, node in enumerate(part.findall('measure'), 1):
            measures.append(measure(node, key, mc, state, events, marks))
    if not events:
        raise ValueError('empty MusicXML')
    if set(parts)-seen:
        raise ValueError('missing MusicXML part')
    missing = {'phrase', 'section', 'form', 'tuning'}
    if any(not e['instrument'] for e in events):
        missing.add('instrument')
    if any(not bar['meter'] for bar in measures):
        missing.add('meter')
    work = score.findtext('work/work-title') or score.findtext('work/work-number')
    if not work:
        missing.add('work')
    return dict(format='musicxml', work=work, movement=score.findtext('movement-title') or path.stem,
                movement_number=score.findtext('movement-number'), events=events, measures=measures,
                missing=sorted(missing), parts=parts, member=member,
                notation=dict(policy='written_order', tuning=None, time_unit='quarter_note', marks=marks,
                              repeat='not_unfolded', ending='not_unfolded', grace='preserve_zero_time',
                              cue='preserve_notated_time', transpose='preserve_written_and_sounding'))
