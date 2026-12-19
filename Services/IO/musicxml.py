"""按谱表和声部顺序读写 MusicXML 子集，读入 3.0/4.0 的 score-partwise 谱。"""

import re
from fractions import Fraction
from math import lcm
from xml.etree import ElementTree as ET


def write(score):
    voices = score['voices']
    if not voices:
        raise ValueError('MusicXML requires at least one part')
    root = ET.Element('score-partwise', version='4.0')
    part_list = ET.SubElement(root, 'part-list')
    for index, events in enumerate(voices, start=1):
        part_id = f'P{index}'
        entry = ET.SubElement(part_list, 'score-part', id=part_id)
        ET.SubElement(entry, 'part-name').text = f'Voice {index}'
        measure = ET.SubElement(ET.SubElement(root, 'part', id=part_id), 'measure', number='1')
        divisions = lcm(*(event['duration'][1] for event in events))
        attributes = ET.SubElement(measure, 'attributes')
        ET.SubElement(attributes, 'divisions').text = str(divisions)
        for event in events:
            n, d = event['duration']
            if n == 0:
                raise ValueError('MusicXML requires positive note and rest durations')
            note = ET.SubElement(measure, 'note')
            p = event['pitch']
            if p is None:
                ET.SubElement(note, 'rest')
            else:
                if not 0 <= p['octave'] <= 9:
                    raise ValueError('MusicXML octave must be in 0..9')
                pitch = ET.SubElement(note, 'pitch')
                for tag, field in [('step', 'letter'), ('alter', 'alter'), ('octave', 'octave')]:
                    ET.SubElement(pitch, tag).text = str(p[field])
            ET.SubElement(note, 'duration').text = str(n * (divisions // d))
    ET.indent(root)
    return ET.tostring(root, encoding='utf-8', xml_declaration=True)


def shape(node, *children, attrs=()):
    """逐项检查结构节点，遇到不支持的属性、子元素或文本就报错。"""
    if set(node.attrib) - set(attrs) or any(c.tag not in children for c in node):
        raise ValueError(f'unsupported children or attributes in <{node.tag}>')
    if (node.text or '').strip() or any((c.tail or '').strip() for c in node):
        raise ValueError(f'unexpected text in <{node.tag}>')


def text(node):
    if len(node) or node.attrib or not (node.text or '').strip():
        raise ValueError(f'expected plain text in <{node.tag}>')
    return node.text.strip()


def integer(node):
    value = text(node)
    if not re.fullmatch(r'[+-]?[0-9]+', value):
        raise ValueError(f'expected an integer in <{node.tag}>')
    return int(value)


def written_interval(shift):
    octaves, semitones = divmod(abs(shift), 12)
    sign = 1 if shift >= 0 else -1
    steps = (0, 1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 6)[semitones]
    return sign * octaves, sign * steps, sign * semitones


def transpose_pitch(pitch, steps, semitones):
    letters = 'CDEFGAB'
    natural = (0,2,4,5,7,9,11)
    i = letters.index(pitch['letter'])
    octaves, j = divmod(i + steps, 7)
    octave = pitch['octave'] + octaves
    if not 0 <= octave <= 9:
        raise ValueError('transposed MusicXML octave outside 0..9')
    alter = pitch['alter'] + semitones + natural[i] - natural[j] - 12*octaves
    return dict(letter=letters[j], alter=alter, octave=octave)


def read_event(note, divisions):
    shape(note, 'pitch', 'rest', 'duration', 'voice', 'type', 'dot', 'stem', 'lyric', 'tie', 'notations',
          'beam', 'accidental', 'staff', attrs=('default-x', 'default-y', 'relative-x', 'relative-y'))
    ties = [x.get('type') for x in note.findall('tie')]
    if ties not in ([], ['start'], ['stop'], ['stop','start']) or ties and note.find('rest') is not None:
        raise ValueError('unsupported children in <note>: invalid tie')
    for node in note.findall('notations'):
        if not ties or any(x.tag != 'tied' for x in node):
            raise ValueError('unsupported notations in <note>')
        shape(node, 'tied')
        if [x.get('type') for x in node] != ties:
            raise ValueError('inconsistent tie notations in <note>')
    for tie in note.findall('tie') + note.findall('notations/tied'):
        shape(tie, attrs=('type',))
    tags = [n.tag for n in note if n.tag in ('pitch', 'rest', 'duration', 'voice')]
    voice_node = note.find('voice')
    voice = text(voice_node) if voice_node is not None else '1'
    if tags[-1:] == ['voice']:
        tags.pop()
    if tags not in (['rest', 'duration'], ['pitch', 'duration']):
        raise ValueError('expected one pitch or rest followed by duration')
    ticks = integer(note.find('duration'))
    if ticks <= 0:
        raise ValueError('MusicXML duration must be positive')
    duration = Fraction(ticks, divisions)
    p = None
    if tags[0] == 'rest':
        rest = note.find('rest')
        shape(rest, attrs=('measure',))
        if rest.get('measure', 'no') not in ('yes', 'no'):
            raise ValueError('invalid MusicXML measure rest')
    else:
        pitch = note.find('pitch')
        shape(pitch, 'step', 'alter', 'octave')
        if [c.tag for c in pitch] not in (['step', 'octave'], ['step', 'alter', 'octave']):
            raise ValueError('invalid pitch structure')
        step, octave = text(pitch[0]), integer(pitch[-1])
        if step not in tuple('CDEFGAB') or not 0 <= octave <= 9:
            raise ValueError('invalid MusicXML step or octave')
        p = dict(letter=step, alter=integer(pitch[1]) if len(pitch) == 3 else 0, octave=octave)
    return voice, p, duration, ties


def read_measure(measure, divisions, start, voices, shift):
    shape(measure, 'print', 'attributes', 'harmony', 'note', 'backup', 'barline',
          attrs=('number', 'width', 'implicit', 'non-controlling'))
    if measure.get('non-controlling', 'no') not in ('yes', 'no'):
        raise ValueError('invalid non-controlling attribute')
    cursor = start
    end = start
    for item in measure:
        if item.tag == 'print':
            continue
        if item.tag == 'barline':
            shape(item, 'bar-style', attrs=('location',))
            if item.get('location', 'right') != 'right' or len(item) != 1 or text(item[0]) != 'light-heavy':
                raise ValueError('unsupported MusicXML barline')
            continue
        if item.tag == 'harmony':
            shape(item, 'root', 'kind')
            if [c.tag for c in item] != ['root','kind'] or text(item[1]) != 'major':
                raise ValueError('expected a major chord symbol')
            root = item[0]
            shape(root, 'root-step', 'root-alter')
            if [c.tag for c in root] not in (['root-step'], ['root-step','root-alter']):
                raise ValueError('invalid chord root structure')
            if text(root[0]) not in tuple('CDEFGAB') or (len(root) == 2 and abs(integer(root[1])) > 1):
                raise ValueError('invalid chord root')
            continue
        if item.tag == 'attributes':
            if end != start:
                raise ValueError('mid-measure attributes are unsupported')
            shape(item, 'divisions', 'key', 'time', 'clef', 'staff-details', 'staves', 'transpose')
            transposes = item.findall('transpose')
            if transposes:
                trans = transposes[0]
                shape(trans, 'diatonic', 'chromatic', 'octave-change')
                if len(transposes) != 1 or [x.tag for x in trans] not in (
                        ['diatonic','chromatic'], ['diatonic','chromatic','octave-change']):
                    raise ValueError('expected diatonic and chromatic transposition in <attributes>')
                octaves = integer(trans[2]) if len(trans) == 3 else 0
                shift = integer(trans[0]) + 7*octaves, integer(trans[1]) + 12*octaves
            for details in item.findall('staff-details'):
                shape(details, attrs=('number', 'print-object'))  # reject retunings
            ds = item.findall('divisions')
            if ds:
                if len(ds) != 1 or (divisions := integer(ds[0])) <= 0:
                    raise ValueError('expected positive divisions')
            continue
        if divisions is None:
            raise ValueError('divisions must be specified before timed events')
        if item.tag == 'backup':
            shape(item, 'duration')
            if len(item) != 1 or (ticks := integer(item[0])) <= 0:
                raise ValueError('expected positive backup duration')
            cursor -= Fraction(ticks, divisions)
            if cursor < start:
                raise ValueError('backup before measure start')
        else:
            voice, pitch, duration, ties = read_event(item, divisions)
            if pitch and shift != (0,0):
                pitch = transpose_pitch(pitch, *shift)
            voices.setdefault(voice, []).append((cursor, pitch, duration, ties))
            cursor += duration
            end = max(end, cursor)
    return divisions, end, shift


def sequential_events(timeline):
    events = []
    end = Fraction(0)
    pending = None
    for start, pitch, duration, ties in sorted(timeline, key=lambda e: e[0]):
        if start < end:
            raise ValueError('overlapping notes or rests within one MusicXML voice')
        if (pending is not None) != ('stop' in ties) or pending and (pitch != pending or start != end):
            raise ValueError('unmatched or discontinuous MusicXML tie')
        if start > end:
            gap = start - end
            events.append(dict(pitch=None, duration=[gap.numerator, gap.denominator]))
        end = start + duration
        if pending:
            duration += Fraction(*events.pop()['duration'])
        events.append(dict(pitch=pitch, duration=[duration.numerator, duration.denominator]))
        pending = pitch if 'start' in ties else None
    if pending:
        raise ValueError('unterminated MusicXML tie')
    return events


def _read_metered_part(part, voices):
    divisions, shift, start = None, (0, 0), Fraction(0)
    grid = dict(meters=[], pickup=None, boundaries=[[0, 1]])
    meter = None
    for index, measure in enumerate(part):
        divisions, end, shift = read_measure(measure, divisions, start, voices, shift)
        times = measure.findall('attributes/time')
        if times:
            if len(times) != 1 or [child.tag for child in times[0]] != ['beats', 'beat-type']:
                raise ValueError('expected one simple time signature')
            meter = [integer(child) for child in times[0]]
        if not meter or min(meter) <= 0:
            raise ValueError('expected a positive time signature')
        width = 4 * Fraction(*meter)
        if measure.get('implicit', 'no') == 'yes':
            if index or not 0 < end < width:
                raise ValueError('invalid pickup measure')
            grid['pickup'] = [end.numerator, end.denominator]
        elif end - start != width:
            raise ValueError('measure duration differs from time signature')
        grid['meters'].append(meter)
        grid['boundaries'].append([end.numerator, end.denominator])
        start = end
    return grid


def read(data):
    return _read(data, False)[0]


def read_with_part_meters(data):
    return _read(data, True)


def _read(data, with_meters):
    root = ET.fromstring(data)
    if root.tag != 'score-partwise' or root.get('version') not in ('3.0', '4.0'):
        raise ValueError('expected MusicXML 3.0 or 4.0 score-partwise')
    shape(root, 'work', 'movement-number', 'movement-title', 'identification', 'defaults', 'credit',
          'part-list', 'part', attrs=('version',))
    parts = root.findall('part')
    lists = root.findall('part-list')
    if len(lists) != 1 or not parts or list(root).index(lists[0]) > list(root).index(parts[0]):
        raise ValueError('expected one part-list followed by parts')
    shape(lists[0], 'part-group', 'score-part')
    ids = []
    for entry in lists[0].findall('score-part'):
        shape(entry, 'part-name', 'part-abbreviation', attrs=('id',))
        part_id = entry.get('id')
        if not part_id or part_id in ids or len(entry.findall('part-name')) != 1:
            raise ValueError('invalid score-part declaration')
        ids.append(part_id)
    if ids != [p.get('id') for p in parts]:
        raise ValueError('part IDs or order differ from the part-list')
    independent = root.find("part/measure[@non-controlling='yes']") is not None
    numbers = [m.get('number') for m in parts[0]]
    for part in parts:
        shape(part, 'measure', attrs=('id',))
        labels = [m.get('number') for m in part]
        if not labels or not all(labels):
            raise ValueError('expected numbered measures')
        if not independent and labels != numbers:
            raise ValueError('measure numbering must match across parts')
    voices = [{} for _ in parts]
    grids = []
    if independent or with_meters:
        grids = [_read_metered_part(part, tracks) for part, tracks in zip(parts, voices)]
        if any(grid['boundaries'][-1] != grids[0]['boundaries'][-1] for grid in grids):
            raise ValueError('independent parts must end together')
    else:
        divisions = [None] * len(parts)
        shifts = [(0,0)] * len(parts)
        start = Fraction(0)
        for measures in zip(*parts):
            ends = []
            for i, measure in enumerate(measures):
                divisions[i], end, shifts[i] = read_measure(measure, divisions[i], start, voices[i], shifts[i])
                ends.append(end)
            next_start = max(ends)
            if next_start == start and len(numbers) > 1:
                raise ValueError('duration of an empty measure in a multi-measure score is unspecified')
            start = next_start
    ordered = []
    for tracks in voices:
        if tracks:
            ordered.extend(sequential_events(timeline) for timeline in tracks.values())
        else:
            ordered.append([])
    return dict(version=1, voices=ordered), grids
