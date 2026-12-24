import csv
import hashlib
import io
import re
from fractions import Fraction
from pathlib import Path

from .dcml import work_id


NATURAL = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
TIES = {1: 'start', 0: 'continue', -1: 'stop'}


def rows(data, required):
    table = csv.DictReader(io.StringIO(data.decode('utf-8-sig')), delimiter='\t', strict=True)
    if not table.fieldnames or required.difference(table.fieldnames):
        raise ValueError('missing DCML columns: '+','.join(sorted(required.difference(table.fieldnames or []))))
    for row in table:
        if None in row or None in row.values():
            raise ValueError(f'inconsistent DCML row {table.line_num}')
        yield table.line_num, {k: v.strip() for k, v in row.items()}


def companion(path, name):
    filename = path.name.removesuffix('.tsv').removesuffix('.notes')+'.'+name+'.tsv'
    return path.parent.parent/name/filename if path.parent.name == 'notes' else path.with_name(filename)


def number(text):
    return Fraction(text) if text else None


def exact(row, key, fallback, losses):
    qb = number(row.get(key))
    whole = number(row.get(fallback))
    if whole is None:
        return qb
    result = 4*whole
    if qb is not None and not agrees(result, row[key]):
        losses.append('conflicting_'+key)
    return result


def agrees(value, text):
    if value == Fraction(text):
        return True
    # DCML 的浮点拍数可能经过舍入，时值以全音符有理数列为准。
    return '.' in text and '/' not in text and abs(value-Fraction(text)) <= Fraction(1, 100000)


def measure_table(data, missing):
    measures = {}
    boundary = None
    for line, row in rows(data, {'mc', 'timesig'}):
        mc = int(row['mc'])
        if mc in measures:
            raise ValueError(f'duplicate DCML measure: {mc}')
        losses = []
        width = exact(row, 'duration_qb', 'act_dur', losses)
        start = number(row.get('quarterbeats'))
        if start is not None and boundary is not None and agrees(boundary, row['quarterbeats']):
            start = boundary
        elif boundary is not None and start != boundary:
            losses.append('discontinuous_measure')
        if start is None or width is None:
            missing.add('measure_time')
            losses.append('missing_measure_time')
        boundary = None if start is None or width is None else start+width
        offset = number(row.get('mc_offset'))
        if not row['timesig']:
            missing.add('meter')
        if row.get('volta'):
            losses.append('ending')
        measures[mc] = dict(part='dcml', mc=mc, measure=row.get('mn') or str(mc), meter=row['timesig'] or None,
                            quarterbeats=None if start is None else str(start),
                            duration_qb=None if width is None else str(width),
                            pickup=mc == 1 and offset is not None and offset > 0,
                            offset_qb=None if offset is None else str(4*offset),
                            source=dict(line=line, raw=row), losses=losses)
    return measures


def spelling(row, midi, losses):
    name = row.get('name') or row.get('pitch_name') or ''
    match = re.fullmatch(r'([A-G])([#b♯♭x]*)(-?\d+)?', name)
    octave = number(row.get('octave'))
    if match:
        letter, signs, suffix = match.groups()
        alter = sum({'#': 1, 'b': -1, '♯': 1, '♭': -1, 'x': 2}[s] for s in signs)
        if suffix:
            if octave is not None and int(suffix) != octave:
                losses.append('conflicting_octave')
            octave = int(suffix)
    elif row.get('tpc'):
        fifths = Fraction(row['tpc'])
        if fifths.denominator != 1:
            losses.append('invalid_tpc')
            return None
        alter, index = divmod(int(fifths)+1, 7)
        letter = 'FCGDAEB'[index]
    else:
        return None
    height = midi-NATURAL[letter]-alter
    if octave is None:
        octave = height/12-1
    if int(octave) != octave or (octave+1)*12 != height:
        losses.append('conflicting_spelling')
        return None
    return dict(letter=letter, alter=alter, octave=int(octave))


def events(data, table, measures, missing):
    required = {'mc', 'staff', 'voice'}
    if table == 'notes':
        required.add('midi')
    for line, row in rows(data, required):
        mc = int(row['mc'])
        bar = measures.get(mc, {})
        losses = []
        width = exact(row, 'duration_qb', 'duration', losses)
        start = number(row.get('quarterbeats'))
        offset = number(row.get('mc_onset'))
        if offset is not None:
            offset *= 4
        origin = number(bar.get('quarterbeats'))
        if origin is not None and offset is not None:
            if start is not None and not agrees(origin+offset, row['quarterbeats']):
                losses.append('conflicting_quarterbeats')
            start = origin+offset
        elif start is not None and origin is not None:
            offset = start-origin
        if start is None or width is None:
            missing.add('event_time')
            losses.append('missing_event_time')
        if not row['staff'] or not row['voice']:
            losses.append('missing_voice')
        rest = table == 'rests' or row.get('rest', '').lower() in ('1', 'true')
        midi = None if rest else number(row['midi'])
        if not rest and midi is None:
            losses.append('missing_pitch')
        pitch = None if midi is None else spelling(row, midi, losses)
        if not rest and pitch is None:
            missing.add('spelling')
        tied = number(row.get('tied'))
        if not rest and 'tied' not in row:
            missing.add('tie')
            losses.append('missing_tie')
        if tied is not None and tied not in TIES:
            losses.append('invalid_tie')
        if row.get('volta'):
            losses.append('ending')
        if row.get('timesig') and bar and row['timesig'] != bar['meter']:
            losses.append('conflicting_meter')
        if row.get('mn') and bar and row['mn'] != bar['measure']:
            losses.append('conflicting_measure')
        if table == 'notes' and 'gracenote' not in row:
            missing.add('grace_column')
        yield dict(part='dcml', staff=row['staff'], voice=row['voice'], mc=mc,
                   measure=row.get('mn') or bar.get('measure') or str(mc),
                   instrument=row.get('instrument') or None, quarterbeats=None if start is None else str(start),
                   duration_qb=None if width is None else str(width), beat_offset=None if offset is None else str(offset),
                   midi=None if midi is None else int(midi) if midi.denominator == 1 else str(midi),
                   pitch=pitch, rest=rest, grace=bool(row.get('gracenote')), cue=False, chord=False,
                   tie=TIES.get(tied), source_id=f'{table}:{line}', source=dict(table=table, line=line, raw=row),
                   losses=losses)


def infer_measures(notes):
    grouped = {}
    for note in notes:
        grouped.setdefault(note['mc'], []).append(note)
    starts = {}
    for mc, events_in_bar in grouped.items():
        origins = {Fraction(e['quarterbeats'])-Fraction(e['beat_offset']) for e in events_in_bar
                   if e['quarterbeats'] is not None and e['beat_offset'] is not None}
        if len(origins) == 1:
            starts[mc] = origins.pop()
    measures = {}
    for mc, start in sorted(starts.items()):
        group = grouped[mc]
        meters = {e['source']['raw'].get('timesig') for e in group}
        if len(meters) != 1 or mc+1 not in starts or starts[mc+1] <= start:
            continue
        # Only adjacent observed onsets establish the right boundary, including for pickups.
        width = starts[mc+1]-start
        measures[mc] = dict(part='dcml', mc=mc, measure=group[0]['measure'], meter=meters.pop(),
                            quarterbeats=str(start), duration_qb=str(width), pickup=False, offset_qb=None,
                            source=dict(method='adjacent_onsets', lines=[group[0]['source']['line'],
                                                                       grouped[mc+1][0]['source']['line']]),
                            losses=['ending'] if any(e['source']['raw'].get('volta') for e in group) else [])
    return measures


def read(path: Path, data: bytes, collection: str):
    missing = {'phrase', 'section', 'form', 'tuning'}
    tables, hashes = {'notes': data}, {}
    for table in ('measures', 'rests'):
        other = companion(path, table)
        if not other.is_file():
            missing.add(table)
            continue
        tables[table] = other.read_bytes()
        hashes[table] = dict(path=other.name, sha256=hashlib.sha256(tables[table]).hexdigest())
    measures = measure_table(tables['measures'], missing) if 'measures' in tables else {}
    notes = [event for table in ('notes', 'rests') if table in tables
             for event in events(tables[table], table, measures, missing)]
    if 'measures' not in tables:
        measures = infer_measures(notes)
    attacks = {}
    for note in notes:
        if note['rest'] or note['grace'] or note['quarterbeats'] is None:
            continue
        key = tuple(note[k] for k in ('staff', 'voice', 'mc', 'quarterbeats'))
        first = attacks.setdefault(key, note)
        if first is not note:
            first['chord'] = note['chord'] = True
    if not notes:
        raise ValueError('empty DCML notes table')
    if any(not event['instrument'] for event in notes):
        missing.add('instrument')
    try:
        work = work_id(collection, path)
    except ValueError:
        work = None
        missing.add('work')
    return dict(format='dcml', movement=path.name.removesuffix('.tsv').removesuffix('.notes'), work=work,
                events=notes, measures=list(measures.values()), missing=sorted(missing), companions=hashes,
                notation=dict(policy='written_order', tuning=None, rests='explicit_only',
                              time_unit='quarter_note', simultaneous='same_staff_voice_onset'))
