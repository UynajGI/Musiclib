import re
from copy import deepcopy

from Services.Composer.composer import _midi_pitch, rational, score_events, validate_score
from Services.Composer.generator_harmony import analyze
from Services.Composer.generator_plan import Plan, boundary, pair, q, scale, triad

from ..benchmark import _locate, _task_context, digest, make_task
from .bank import SPLITS
from .registry import AXES


VERSION = 1
SCHEMA = 'musiclib.benchmark.v3.task'
TASK_TYPES = frozenset(AXES['task'])
EDIT = {'local_edit', 'infill', 'error_repair'}
FIXED = {'harmonization', 'voice_completion'}
ERRORS = {'error_detection', 'error_repair'}
NO_SCORE = {'free_generation', 'constrained_generation', 'melodization'}
OUTPUT = {'error_detection': 'event_categories.v1', 'orchestration': 'instrument_assignment.v1'}
FIELDS = {'plan', 'score', 'development', 'allowed_pitches', 'durations', 'fixed_parts',
          'intervals', 'target_pitch_classes', 'instrument_ranges'}


class MissingEvidence(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ValueError(message)


def label(value):
    return isinstance(value, str) and re.fullmatch(r'[\w./:-]{1,128}', value) is not None


def score_index(score):
    validate_score(score)
    require(set(score) == {'version', 'voices'} and type(score['version']) is int, 'expected inline ScoreData v1')
    for voice in score['voices']:
        for event in voice:
            require(set(event) == {'id', 'duration', 'pitch'} and label(event['id']), 'invalid event or metadata')
            pitch = event['pitch']
            require(pitch is None or len(pitch['letter']) == 1 and 0 <= _midi_pitch(pitch) <= 127,
                    'unsupported pitch')
    score_events(score)
    return _locate(score)


def _plan(data, kind):
    plan = Plan.restore(data)
    names = data['names']
    require(isinstance(names, list) and len(set(names)) == len(names) and set(names) == set(data['parts'])
            and all(map(label, names)) and all(label(name) for name, _ in data['sections']), 'invalid plan names')
    scale(data['key'])
    require(all(type(n) is int and n > 0 for n in data['meter']) and rational(data['width']) == 4*rational(data['meter']),
            'invalid meter')
    for lo, hi in data['parts'].values():
        require(type(lo) is type(hi) is int and 0 <= lo < hi <= 127, 'invalid or fixed pitch range')
    # Rebuild the public defaults rather than forwarding arbitrary Composer state or bindings.
    defaults = Plan(key=data['key'], meter=data['meter'], sections=data['sections'], parts=data['parts']).data
    mutable = {'version', 'names', 'rules', 'chords', 'rhythms', 'bpm'}
    extensions = {'meters', 'pickup', 'boundaries', 'track', 'chorale', 'functional', 'cadence'}
    require(set(defaults) <= set(data) <= set(defaults) | extensions
            and all(data[k] == defaults[k] for k in defaults.keys() - mutable), 'private or unsupported plan fields')
    require(type(data['bpm']) is int and data['bpm'] > 0, 'invalid tempo')
    require(all(label(r['id']) and r['severity'] == 'hard' and r['id'] not in {'range', 'form_length', 'spelled_interval'}
                for r in data['rules']), 'hard, unambiguous formal rules required')
    for rule in data['rules']:
        if rule.get('kind') in ('pitch', 'sonority') and not rule['modulo_octave']:
            require(len(set(map(str, rule['allowed']))) > 1, 'literal answer in plan rule')
    if data['rhythms']:
        require(kind in {'constrained_generation', 'local_edit'}, 'implicit future rhythm')
        for name, rows in data['rhythms'].items():
            require(name in names and rows, 'invalid rhythm part')
            for row in rows:
                for event in row:
                    require(event == dict(id=None, duration=pair(event['duration']), origin=[], rest=False)
                            and rational(event['duration']) > 0, 'bound material in rhythm')
    if 'track' not in data:
        require(not {'chorale', 'functional', 'cadence'} & set(data), 'missing harmony track')
        for chord in data['chords']:
            triad(data['key'], chord)
        return plan
    require(type(data['chorale']) is type(data['functional']) is bool and
            (not data['chorale'] or len(names) == 4), 'invalid part writing')
    cursor = 0
    for span in data['track']:
        require(set(span) == {'start', 'end', 'choices', 'key'} and span['choices']
                and cursor == rational(span['start']) < rational(span['end']), 'invalid harmony span')
        scale(span['key'])
        for symbol in span['choices']:
            analyze(span['key'], symbol)
        cursor = rational(span['end'])
    require(cursor == boundary(data, data['bars']) and data['chords'] == list(dict.fromkeys(
        symbol for span in data['track'] for symbol in span['choices'])), 'inconsistent harmony track')
    from Services.Composer.generator_harmony import CADENCES
    require(data['cadence'] is None or data['cadence'] in CADENCES, 'invalid cadence')
    return plan


def kernel_task(task):
    kind, inputs = task['task_type'], task['input']
    kernel = 'continuation' if kind == 'continuation' else 'local_edit' if kind in EDIT else 'constrained_generation'
    split = task['split']
    core = make_task(task['task_id'], kernel, inputs['plan'], source_group='public',
                     split='train' if split == 'train' else 'dev', training_allowed=split == 'train',
                     input_score=inputs['score'] if kernel != 'constrained_generation' else None,
                     rules=task['rules'], harmony=task['harmony'], domain=task['domain'],
                     locked_event_ids=task['locked_event_ids'] if kernel != 'constrained_generation' else [],
                     writable_window=task['writable_window'], version=VERSION)
    core.update(split=split, source_split=split)
    for name in ('development', 'durations', 'allowed_pitches'):
        if name in inputs:
            core['input'][name] = inputs[name]
    return core


def _window(window, end):
    require(isinstance(window, dict) and set(window) == {'start', 'end'}, 'expected edit window')
    for value in window.values():
        require(type(value) is int or isinstance(value, list) and rational(value) >= 0, 'invalid exact boundary')
    start, stop = q(window['start']), q(window['end'])
    require(0 <= start < stop <= end, 'out of bounds window')
    return start, stop


def _locks(kind, inputs, window, requested):
    data, parent = inputs['plan'], inputs['score']
    require(isinstance(requested, list) and all(map(label, requested)) and len(set(requested)) == len(requested),
            'invalid locks')
    if kind not in EDIT:
        require(window is None, 'unexpected window')
    if kind in NO_SCORE:
        require(parent is None and not requested, 'unexpected source or locks')
        return []
    events = score_index(parent)
    names, voices = data['names'], parent['voices']
    end = boundary(data, data['bars'])
    if kind in FIXED:
        fixed = inputs['fixed_parts']
        require(isinstance(fixed, list) and fixed == [name for name in names if name in fixed]
                and len(names) >= 2 and len(fixed) == (1 if kind == 'harmonization' else len(names)-1),
                'invalid fixed parts')
        require(len(voices) == len(fixed), 'only fixed parts may be exposed')
    else:
        require(len(voices) == len(names), 'unexpected source parts')
    ends = {sum(q(e['duration']) for e in voice) for voice in voices}
    require(len(ends) == 1 and (max(ends) < end if kind == 'continuation' else ends == {end}), 'invalid source length')
    require(all(any(e['pitch'] is not None for e in voice) for voice in voices), 'silent source part')
    if kind not in EDIT:
        mandatory = set() if kind in {'variation', 'style_transfer'} else set(events)
        require(not requested or set(requested) == mandatory, 'inconsistent locks')
        return sorted(mandatory)
    start, stop = _window(window, end)
    inside = {eid for eid, (_, a, b, _) in events.items() if start <= a < b <= stop}
    outside = events.keys() - inside
    require(set(requested) <= events.keys() and inside - set(requested), 'empty edit or unknown lock')
    if kind == 'local_edit':
        require(outside or requested, 'local edit requires protected context')
    if kind == 'infill':
        require(0 < start < stop < end and len(inside) == len(voices)
                and all(events[eid][1:3] == (start, stop) and events[eid][3]['pitch'] is None for eid in inside)
                and not set(requested) & inside, 'infill requires one masked rest per part')
        for vi in range(len(voices)):
            sounds = [(a,b) for i,a,b,e in events.values() if i == vi and e['pitch'] is not None]
            require(any(b <= start for a,b in sounds) and any(a >= stop for a,b in sounds), 'missing infill context')
    return sorted(outside | set(requested))


def _conditions(kind, inputs):
    names = inputs['plan']['names']
    optional = {'development', 'allowed_pitches', 'durations'} if kind == 'constrained_generation' else set()
    if kind in {'continuation', 'local_edit', 'infill'}:
        optional.update({'development', 'allowed_pitches'})
    if kind in ERRORS:
        optional.add('intervals')
    required = {'plan', 'score'}
    if kind in FIXED:
        required.add('fixed_parts')
    if kind == 'orchestration':
        required.add('instrument_ranges')
    if kind == 'style_transfer':
        required.add('target_pitch_classes')
    require(required <= set(inputs) <= required | optional, 'missing or extraneous task conditions')
    require(type(inputs.get('development', False)) is bool, 'invalid development flag')
    for domain in inputs.get('allowed_pitches', []):
        require(isinstance(domain, list) and len(set(domain)) == len(domain) >= 2, 'literal answer in pitch domain')
    for duration in inputs.get('durations', []):
        require(type(duration) is int and duration > 0 or isinstance(duration, list) and rational(duration) > 0,
                'invalid duration')
    if 'intervals' in inputs:
        pairs = inputs['intervals']
        require(len(names) == 2 and isinstance(pairs, list) and pairs and all(
            isinstance(p, list) and len(p) == 2 and all(type(x) is int for x in p) for p in pairs), 'invalid intervals')
    if kind == 'melodization':
        require(len(names) == 1, 'melodization requires one output part')
    if kind == 'style_transfer':
        pcs = inputs['target_pitch_classes']
        require(isinstance(pcs, list) and 1 < len(set(pcs)) == len(pcs) < 12 and
                all(type(v) is int and v in range(12) for v in pcs), 'invalid target pitch classes')
    if kind == 'orchestration':
        ranges = inputs['instrument_ranges']
        require(isinstance(ranges, dict) and len(ranges) >= max(2, len(names)) and all(map(label, ranges)),
                'invalid instrument roster')
        for lo, hi in ranges.values():
            require(type(lo) is type(hi) is int and 0 <= lo < hi <= 127, 'invalid instrument range')


def assemble(kind, split, domain, level, difficulty, inputs, rules, harmony, locks, window):
    require(kind in TASK_TYPES and split in SPLITS and domain in AXES['tradition'] and level in AXES['level']
            and label(difficulty) and difficulty not in AXES['level'], 'invalid task registration')
    if domain != 'western_tonal':
        raise MissingEvidence('missing tradition-specific scoring rules: ' + domain)
    _plan(inputs['plan'], kind)
    _conditions(kind, inputs)
    require(isinstance(rules, list) and rules and all(map(label, rules)), 'expected hard rules')
    declared = {r['id'] for r in inputs['plan']['rules']}
    require(declared <= set(rules), 'undeclared formal rules')
    locked = _locks(kind, inputs, window, locks)
    task = dict(schema=SCHEMA, version=VERSION, task_type=kind, split=split, domain=domain,
                level=level, difficulty=difficulty, input=inputs, rules=rules, harmony=harmony,
                locked_event_ids=locked, writable_window=window, output=OUTPUT.get(kind, 'ScoreData.v1'))
    task['task_id'] = digest(task)
    _task_context(kernel_task(task))
    return deepcopy(task)
