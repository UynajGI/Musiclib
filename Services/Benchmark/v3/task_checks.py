from itertools import pairwise

from Services.Composer.generator_check import windows
from Services.Composer.generator_harmony import tones, track
from Services.Composer.generator_plan import bar_at, boundary, q

from ..benchmark import _locate
from .bank import key, score_response
from .task_contract import FIXED, EDIT, ERRORS, kernel_task, require, score_index


def diagnostic(task, category, events, index, source, expected, actual):
    plan = task['input']['plan']
    locations = []
    for eid in dict.fromkeys(events):
        if eid not in index:
            continue
        vi, start, stop, _ = index[eid]
        bar = bar_at(plan, start)
        locations.append(dict(event=eid, voice=vi, bar=bar+1, beat=str(start-boundary(plan, bar)+1),
                              start=str(start), end=str(stop), source=source))
    return dict(task=task['task_id'], version=task['version'], rule=category, locations=locations,
                scope='event' if locations else 'score', applicability=dict(task_type=task['task_type']),
                expected=expected, actual=actual)


def _grid(voice):
    return [(q(e['duration']), e['pitch'] is None) for e in voice]


def _intervals(voice):
    values = [key(e) for e in voice if e['pitch'] is not None]
    return [b-a for a,b in pairwise(values)]


def _material(voice):
    return [(q(e['duration']), e['pitch']) for e in voice]


def _correspondence(kind, inputs, voices, add):
    for source, voice in zip(inputs['score']['voices'], voices, strict=True):
        ids = [e['id'] for e in voice]
        before, after = _intervals(source), _intervals(voice)
        add('source_rhythm', ids, _grid(source) == _grid(voice))
        add('source_contour', ids, bool(before) and len(before) == len(after) and all(
            (a > 0) - (a < 0) == (b > 0) - (b < 0) for a,b in zip(before, after)))
        if kind == 'variation':
            add('varied_intervals', ids, before != after)
            continue
        pcs = inputs['target_pitch_classes']
        add('source_outside_target', ids, any(key(e) % 12 not in pcs for e in source if e['pitch'] is not None))
        for event in voice:
            if event['pitch'] is not None:
                add('target_pitch_classes', [event['id']], key(event) % 12 in pcs)


def _harmony(task, score, add):
    plan = task['input']['plan']
    frames = windows(score)
    for i, span in enumerate(track(plan)):
        start, stop = q(span['start']), q(span['end'])
        chord = set(tones(plan, i, task['harmony'][i]))
        sounded = False
        for frame in frames:
            if q(frame['end']) <= start or stop <= q(frame['start']):
                continue
            pcs = {e['key'] % 12 for e in frame['active']}
            ids = [e['id'] for e in frame['active']]
            sounded |= bool(pcs)
            if task['task_type'] == 'melodization':
                add('melody_chord_tones', ids, pcs <= chord)
            else:
                add('harmonic_realization', ids, pcs == chord)
        add('sounding_harmony_span', [], sounded)


def _spelling(inputs, score, add):
    notes = {eid:e['pitch'] for eid, (_,_,_,e) in _locate(score).items()}
    for frame in windows(score):
        active = frame['active']
        ids = [e['id'] for e in active]
        if len(active) != 2:
            add('simultaneous_interval', ids, False)
            continue
        left, right = active
        x, y = (notes[eid] for eid in ids)
        distance = 7*(y['octave']-x['octave']) + 'CDEFGAB'.index(y['letter']) - 'CDEFGAB'.index(x['letter'])
        add('spelled_interval', ids, [distance, right['key']-left['key']] in inputs['intervals'])


def _edit(task, score, index, add):
    kind = task['task_type']
    parent = task['input']['score']
    before = _locate(parent)
    start, stop = (q(task['writable_window'][k]) for k in ('start', 'end'))
    if kind == 'infill':
        for vi, voice in enumerate(score['voices']):
            ids = [eid for eid,(i,a,b,e) in index.items() if i == vi and start <= a < b <= stop]
            add('filled_window', ids or [e['id'] for e in voice], any(index[eid][3]['pitch'] is not None for eid in ids))
        return
    changed = [eid for eid in before.keys() & index.keys() if before[eid] != index[eid]]
    add('material_edit', sorted(changed), any(_material(v) != _material(w) for v,w in zip(
        parent['voices'], score['voices'], strict=True)))
    if kind == 'error_repair':
        for eid in sorted(before.keys() | index.keys()):
            a, b = before.get(eid), index.get(eid)
            add('repair_event_grid', [eid], a is not None and b is not None and a[:3] == b[:3]
                and (a[3]['pitch'] is None) == (b[3]['pitch'] is None))


def _instruments(inputs, score, assignment, add):
    names, ranges = inputs['plan']['names'], inputs['instrument_ranges']
    require(isinstance(assignment, dict) and set(assignment) == set(names)
            and all(isinstance(v, str) and v in ranges for v in assignment.values()), 'invalid instrument assignment')
    add('distinct_instruments', [], len(set(assignment.values())) == len(names))
    for part, original, voice in zip(names, inputs['score']['voices'], score['voices'], strict=True):
        add('orchestration_material', [e['id'] for e in voice], voice == original)
        lo, hi = ranges[assignment[part]]
        for event in voice:
            if event['pitch'] is not None:
                add('instrument_range', [event['id']], lo <= key(event) <= hi)


def audit_score(task, score, assignment, probe):
    kind, inputs = task['task_type'], task['input']
    plan = inputs['plan']
    index = score_index(score)
    outcome = score_response(kernel_task(task), score)
    if outcome['status'] in ('task_mismatch', 'parse_error'):
        return outcome
    rows = {}

    def add(category, ids, valid):
        row = rows.setdefault(category, dict(rule_id=category, layer='program', severity='hard',
                                             applicable=True, valid=True, coverage=0, checks=[], violations=[]))
        check = dict(events=ids, valid=valid)
        row['checks'].append(check)
        row['coverage'] += 1
        if valid:
            return
        row['valid'] = False
        row['violations'].append(check)
        outcome['diagnostics'].append(diagnostic(task, category, ids, index, 'response', True, check))

    voices = score['voices']
    for voice in voices:
        add('sounding_part', [e['id'] for e in voice], any(e['pitch'] is not None for e in voice))
    if kind == 'continuation':
        prefix = _locate(inputs['score'])
        for voice in voices:
            ids = [e['id'] for e in voice if e['id'] not in prefix]
            add('sounding_continuation', ids, any(index[eid][3]['pitch'] is not None for eid in ids))
    if kind in EDIT and not probe:
        _edit(task, score, index, add)
    if kind in FIXED:
        for name, original in zip(inputs['fixed_parts'], inputs['score']['voices'], strict=True):
            voice = voices[plan['names'].index(name)]
            add('fixed_part', [e['id'] for e in original+voice], original == voice)
    if kind in {'melodization', 'harmonization'}:
        _harmony(task, score, add)
    if kind in {'variation', 'style_transfer'}:
        _correspondence(kind, inputs, voices, add)
    if kind == 'orchestration':
        _instruments(inputs, score, assignment, add)
    if kind in ERRORS and 'intervals' in inputs:
        _spelling(inputs, score, add)
    outcome['program'].extend(rows.values())
    if outcome['diagnostics']:
        outcome.update(success=0, status='failed')
    return outcome
