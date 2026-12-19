from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import groupby, product
import json
from time import perf_counter

from . import composer as c
from .generator_harmony import slot, tones, track
from .generator_plan import Note, Plan, Relative, Rest, _bound_material, boundary, harmony_at, pair, q, rhythm_options


def _model(family, program, low, high, shift, capacity, span, breath, techniques):
    return dict(family=family, program=program, range=[low, high], written_shift=shift,
                polyphony=capacity, hand_span=span, breath_seconds=breath,
                techniques=['ordinary', *techniques], dynamics=[1,127],
                unmodeled=['fingering', 'instrument_change_time', 'fatigue'])


_MODELS = {
    'violin': _model('strings',40,55,96,0,1,None,None,['pizzicato','mute']),
    'viola': _model('strings',41,48,84,0,1,None,None,['pizzicato','mute']),
    'cello': _model('strings',42,36,76,0,1,None,None,['pizzicato','mute']),
    'flute': _model('woodwind',73,60,93,0,1,None,12,['flutter']),
    'clarinet_bb': _model('woodwind',71,50,89,2,1,None,12,[]),
    'horn_f': _model('brass',60,34,77,7,1,None,10,['mute']),
    'trumpet_bb': _model('brass',56,52,82,2,1,None,10,['mute']),
    'oboe': _model('woodwind',68,58,88,0,1,None,10,[]),
    'bassoon': _model('woodwind',70,34,75,0,1,None,12,[]),
    'trombone': _model('brass',57,40,72,0,1,None,10,['mute']),
    'tuba': _model('brass',58,28,60,0,1,None,10,[]),
    'double_bass': _model('strings',43,28,67,12,1,None,None,['pizzicato']),
    'piano': _model('keyboard',0,21,108,0,10,12,None,['pedal']),
    'guitar': _model('guitar',24,40,83,12,6,None,None,['mute']),
    'bass': _model('bass',33,28,67,12,1,None,None,['mute']),
    'drums': _model('percussion',0,35,81,0,4,None,None,[]),
}


def ensemble(data, assignments, registry):
    if set(assignments) != set(data['names']) or 'orchestra' in data:
        raise ValueError('one assignment per part required, incompatible with orchestrate')
    models = {**_MODELS, **registry}
    rows = {}
    for part, entry in assignments.items():
        item = dict(instrument=entry) if isinstance(entry, str) else dict(entry)
        name = item.pop('instrument')
        if name not in models:
            raise ValueError('unknown instrument: ' + name)
        rows[part] = dict(instrument=name, model=models[name], player=item.pop('player',part),
                          hand=item.pop('hand',None), technique=item.pop('technique','ordinary'))
        if 'change_ms' in item:
            rows[part]['change_ms'] = item.pop('change_ms')
        if item:
            raise ValueError('unknown assignment fields: ' + str(sorted(item)))
    return rows


@dataclass(frozen=True, init=False)
class Draft:
    raw: bytes

    def __init__(self, plan: Plan, *, materials: dict, players: dict, registry=None):
        data = plan.data
        if data['edit'] or 'ensemble' in data or 'orchestra' in data:
            raise ValueError('draft requires a plan before revision and instrumentation')
        names = data['names']
        if set(players) != set(names) or any(not isinstance(v, (list, tuple)) or not v for v in players.values()):
            raise ValueError('one nonempty list of player assignments per part required')
        occupied = set(data['lines']) | set(data['rhythms']) | {row['part'] for row in data.get('phrases', [])}
        for name, material in materials.items():
            if not isinstance(name, str) or not name or set(material) != {'score', 'parts'}:
                raise ValueError('expected named material with score and parts')
            parts = material['parts']
            if (not isinstance(parts, (list, tuple)) or not parts or len(set(parts)) != len(parts)
                    or not set(parts) <= set(names) - occupied):
                raise ValueError('material requires distinct free target parts')
            _bound_material(parts[0], material['score'], 'exact', plan.boundaries[-1])
        frozen = dict(version=1, status='draft', plan=data, materials=materials, players=players,
                      registry=registry or {})
        object.__setattr__(self, 'raw', c.canonical(frozen))

    @property
    def data(self):
        return json.loads(self.raw)

    @classmethod
    def restore(cls, data):
        if (not isinstance(data, dict) or set(data) != {'version','status','plan','materials','players','registry'}
                or data['version'] != 1 or data['status'] != 'draft'):
            raise ValueError('invalid draft format')
        return cls(Plan.restore(data['plan']), materials=data['materials'], players=data['players'], registry=data['registry'])

    def solve(self, *, seed=0, max_assignments=128, max_nodes=50000, timeout_ms=None):
        data = self.data
        result, report = _assign(Plan.restore(data['plan']), data['players'], data['registry'], data['materials'],
                                 seed, max_assignments, max_nodes, timeout_ms)
        report['draft_sha256'] = c.digest(data)
        return result, report


def assign_players(plan, choices, *, registry=None, seed=0, max_assignments=128, max_nodes=50000, timeout_ms=None):
    return _assign(plan, choices, registry, {}, seed, max_assignments, max_nodes, timeout_ms)


def _draft_lines(plan, materials, seed):
    from .generator import compile_plan
    problem = compile_plan(plan, seed=seed)
    reserved = {item['id'] or f'g:{key[2:]}:{index}'
                for key, options in problem.rhythm.items() for option in options
                for index, item in enumerate(option['items'])}
    counts = Counter(e['id'] for m in materials.values() for e in m['score']['voices'][0])
    used = reserved.union(counts)
    lines = {}
    for name, material in materials.items():
        items, _ = _bound_material(material['parts'][0], material['score'], 'exact', plan.boundaries[-1])
        for item in items:
            source = item['id']
            origin = dict(material=name, source=source)
            item['origin'] = [origin]
            if counts[source] == 1 and source not in reserved:
                continue
            identity = 'draft:' + c.digest(origin)
            while identity in used:
                identity += '_'
            used.add(identity)
            item['id'] = identity
            item['fixed'] = dict(item['fixed'], id=identity)
        lines[name] = items
    return lines


def _placements(plan, materials, names, choices, seed):
    lines = _draft_lines(plan, materials, seed) if materials else {}
    for targets in product(*(entry['parts'] for entry in materials.values())):
        placement = dict(zip(materials, targets, strict=True))
        if len(set(targets)) != len(targets):
            yield placement, None, None
            continue
        fixed = plan
        for name, part in placement.items():
            fixed = fixed._line(part, lines[name])
        for row in product(*(choices[p] for p in names)):
            yield placement, fixed, dict(zip(names, row, strict=True))


def _assign(plan, choices, registry, materials, seed, max_assignments, max_nodes, timeout_ms):
    from .generator import solve
    names = plan.data['names']
    if set(choices)!=set(names) or any(not isinstance(row,(list,tuple)) or not row for row in choices.values()):
        raise ValueError('one nonempty list of player assignments per part required')
    if any(type(n)!=int or n<1 for n in (max_assignments,max_nodes)) or (
            timeout_ms is not None and (type(timeout_ms)!=int or timeout_ms<1)):
        raise ValueError('positive assignment and search budgets required')
    started = perf_counter()
    report = dict(seed=seed,max_assignments=max_assignments,max_nodes=max_nodes,timeout_ms=timeout_ms,
                  attempts=[],nodes=0,status='budget_exhausted')
    for placement, fixed, assignment in _placements(plan, materials, names, choices, seed):
        remaining = None if timeout_ms is None else timeout_ms-int((perf_counter()-started)*1000)
        if len(report['attempts'])>=max_assignments or report['nodes']>=max_nodes or remaining is not None and remaining<=0:
            return None,report
        if fixed is None:
            report['attempts'].append(dict(placement=placement, nodes=0, stop='part_collision',
                                           status='infeasible_in_domain', rules=['distinct_parts']))
            continue
        candidate = fixed.ensemble(assignment,registry=registry)
        result = solve(candidate,seed=seed,max_solutions=1,max_nodes=max_nodes-report['nodes'],timeout_ms=remaining)
        record = result.record
        report['nodes'] += record['nodes']
        report['attempts'].append(dict(assignment=assignment,nodes=record['nodes'],stop=record['stop'],
                                       status='feasible' if result.feasible else record['status'],
                                       rules=sorted({entry['rule'] for entry in record['deletions']})))
        if placement:
            report['attempts'][-1]['placement'] = placement
        if result.feasible:
            if placement:
                report['placement'] = placement
            report.update(status='feasible',assignment=assignment)
            return result,report
        if record['status']=='budget_exhausted':
            return None,report
    report['status'] = 'infeasible_in_domain'
    return None,report


def _verify_source(plan, score, harmony):
    from .generator_check import verify_plan
    source = verify_plan(plan, score, harmony)
    if source['status'] != 'passed':
        raise ValueError(f"invalid source score: check plan locks and constraints: {source['violations']}")


def _merge_line(target, origins, voices, end, ids):
    notes = sorted((a, b, part, e) for part in origins for a, b, e in c._time_voice(voices[part])
                   if e['pitch'] is not None)
    line, mapping = [], []

    def append(event):
        name = f'merge:{target}:{len(line)}'
        while name in ids:
            name += '_'
        ids.add(name)
        line.append(dict(event, id=name))
        return name

    stop = q(0)
    for a, b, part, event in notes:
        if a < stop:
            last = mapping[-1]
            return None, mapping, dict(kind='merge_overlap', target=target, start=pair(a), end=pair(min(b, stop)),
                                        parts=[last['part'], part], events=[last['event'], event['id']])
        if a > stop:
            append(dict(pitch=None, duration=pair(a-stop)))
        mapping.append(dict(part=part, event=event['id'], target_event=append(event), start=pair(a), end=pair(b)))
        stop = b
    if stop < end:
        append(dict(pitch=None, duration=pair(end-stop)))
    return line, mapping, None


def expand_ensemble(plan, score, harmony, choices, *, doublings=None, lines=None, replacements=None, merges=None,
                    registry=None, seed=0, max_assignments=128, max_nodes=50000, timeout_ms=None):
    data = plan.data
    if 'ensemble' not in data or data.get('phrases') or data.get('chorale') or data.get('pedal_bass'):
        raise ValueError('expected ensemble without phrase domains, strict chorale or pedal bass')
    _verify_source(plan, score, harmony)
    doublings, lines, replacements = doublings or {}, lines or {}, replacements or {}
    merges = {} if merges is None else merges
    names = set(data['names'])
    if (not isinstance(merges, dict) or not choices or names.intersection(choices)
            or set(choices) != set(doublings) | set(lines) | set(merges)
            or len(choices) != len(doublings) + len(lines) + len(merges)
            or any(not isinstance(p, str) or not p for p in choices)
            or any(not isinstance(row, (list, tuple)) or not row for row in choices.values())):
        raise ValueError('each new part needs one line, doubling or merge and a list of assignments')
    for part, origins in merges.items():
        if (not isinstance(origins, (list, tuple)) or len(origins) < 2
                or any(not isinstance(p, str) or p not in names or p in replacements for p in origins)
                or len(set(origins)) != len(origins)):
            raise ValueError('merge requires distinct, unchanged source parts: ' + part)
    if not set(replacements) <= names:
        raise ValueError('replacement requires an existing part')
    for part in replacements:
        if (data['locks'].get(part) or data['edit'] or part in data.get('bindings', {})
                or any('fixed' in event for event in data['lines'].get(part, []))):
            raise ValueError('cannot replace locked material: ' + part)
    for part, (origin, octaves) in doublings.items():
        if origin not in names or type(octaves) != int:
            raise ValueError('expected an existing source part and integer octaves for ' + part)

    models = dict(registry or {})
    assignments = {}
    for part, row in data['ensemble'].items():
        if models.setdefault(row['instrument'], row['model']) != row['model']:
            raise ValueError('cannot change source instrument model: ' + row['instrument'])
        assignments[part] = [{k: v for k, v in row.items() if k != 'model'}]
    assignments.update(choices)
    # A new ensemble has no same-size edit parent. Freeze the verified revision instead.
    if data['edit']:
        for part in data['names']:
            data['locks'][part] = ['duration', 'onset', 'pitch', 'rest']
        data['edit'] = None
    end = boundary(data, data['bars'])
    meters = data.pop('part_meters', {})
    controls = data['controls']
    data.update(lines={}, rhythms={}, controls=[r for r in controls if r['kind'] != 'part_downbeat'])
    voices = dict(zip(data['names'], score['voices'], strict=True))
    changes = dict(source_sha256=c.digest(score), preserved=sorted(names - set(replacements)),
                   replaced=sorted(replacements), added=list(choices))
    if merges:
        ids = set(c.score_events(score))
        changes['merged'] = {}
        for target, origins in merges.items():
            line, mapping, conflict = _merge_line(target, origins, voices, end, ids)
            if conflict:
                return None, dict(changes, status='infeasible_in_domain', conflict=conflict, attempts=[], nodes=0,
                                  seed=seed, max_assignments=max_assignments, max_nodes=max_nodes, timeout_ms=timeout_ms)
            voices[target] = line
            changes['merged'][target] = mapping
    for part, voice in voices.items():
        if part not in replacements:
            data['lines'][part], _ = _bound_material(part, dict(version=1, voices=[voice]), 'exact', end)
    data['names'].extend(choices)
    data['parts'].update({part: [0, 127] for part in choices})
    data['ensemble'] = ensemble(data, {p: row[0] for p, row in assignments.items()}, models)
    expanded = Plan.restore(data)
    for part, music in {**replacements, **lines}.items():
        expanded = expanded.line(part, music)
    for part, (origin, octaves) in doublings.items():
        expanded = expanded.double(origin, part, octaves=octaves)
        if origin in meters:
            meters[part] = meters[origin]
    if meters:
        expanded = expanded._update(part_meters=meters, controls=controls)
    expanded = expanded.require(harmony_at(list(range(len(harmony)))) == harmony)
    result, report = assign_players(expanded, assignments, registry=models, seed=seed,
                                    max_assignments=max_assignments, max_nodes=max_nodes, timeout_ms=timeout_ms)
    report.update(changes)
    return result, report


def _match_chords(data, items, line, choices):
    for item, (a, _, event) in zip(items, line, strict=True):
        relative = item.get('relative', {})
        if relative.get('reference') != 'chord' or event['pitch'] is None:
            continue
        i = slot(data, a)
        key = c._midi_pitch(event['pitch'])
        ref = Relative(**relative)
        choices[i] = [s for s in choices[i] if ref.matches(key, tones(data, i, s))]


def _source_harmony(data, score):
    choices = [span['choices'] for span in track(data)]
    for row in data['controls']:
        if row['kind'] == 'harmony_at':
            for i, symbol in zip(row['bars'], row['values'], strict=True):
                choices[i] = [s for s in choices[i] if s == symbol]
    for part, voice in zip(data['names'], score['voices'], strict=True):
        if not data['locks'].get(part) or part not in data['lines']:
            continue
        _match_chords(data, data['lines'][part], c._time_voice(voice), choices)
    if not all(choices):
        raise ValueError('invalid source score: harmony conflicts with plan locks')
    return choices


def _check_locked_rhythm(data, part, line, choices):
    from .generator_check import _material
    cursor, previous = 0, None
    for bar in range(data['bars']):
        stop = boundary(data, bar+1)
        begin = cursor
        while cursor < len(line) and line[cursor][0] < stop:
            cursor += 1
        segment = line[begin:cursor]
        for row in rhythm_options(data, part, bar):
            if len(row) != len(segment):
                continue
            possible = choices.copy()
            _match_chords(data, row, segment, possible)
            if not all(possible):
                continue
            chords = [tones(data, i, symbols[0]) for i, symbols in enumerate(possible)]
            if _material(row, segment, chords, data, previous):
                break
        else:
            raise ValueError(f'score conflicts with rhythm lock: {part} bar {bar}')
        if data['version'] >= 2:
            for _, _, event in segment:
                if event['pitch'] is not None:
                    previous = c._midi_pitch(event['pitch'])


def _keyboard_notes(plan, data, score, harmony):
    c.validate_score(score)
    if any(not e.get('id') or 'pitch' not in e for line in score['voices'] for e in line):
        raise ValueError('source events require ids and explicit pitches or rests')
    c.score_events(score)
    chords = []
    if harmony is None:
        choices = _source_harmony(data, score)
        if all(len(row) == 1 for row in choices):
            harmony = [row[0] for row in choices]
        else:
            chords = [tones(data, i, row[0]) for i, row in enumerate(choices)]
    if harmony is not None:
        _verify_source(plan, score, harmony)
    elif data['edit']:
        from .generator_check import edit_errors
        if edit_errors(data, score, data['edit']['harmony']):
            raise ValueError('score conflicts with plan edit locks')
    end = boundary(data, data['bars'])
    notes = []
    for part, voice in zip(data['names'], score['voices'], strict=True):
        line = c._time_voice(voice)
        if line[-1][1] != end:
            raise ValueError('score duration differs from plan')
        items = data['lines'].get(part, [])
        if harmony is None and data['locks'].get(part) and part in data['rhythms']:
            _check_locked_rhythm(data, part, line, choices)
        if harmony is None and items and (data['locks'].get(part) or any('fixed' in item for item in items)):
            from .generator_check import _material
            if not _material(items, line, chords, data):
                raise ValueError('score conflicts with plan lock or bound material: ' + part)
        for a,b,e in line:
            if e.get('tie'):
                raise ValueError('merge tied segments before keyboard reduction')
            if e['pitch'] is not None:
                notes.append((a,b,c._midi_pitch(e['pitch']),part,e))
    return sorted(notes, key=lambda note: (note[0], note[2]))


def _hands(pitch):
    return ('left','right') if pitch < 60 else ('right','left')


def _key_fits(held, pitch, hand, span, capacity):
    count = 0
    for key, side in held:
        if key == pitch:
            return False
        if side == hand:
            count += 1
            if count >= capacity or abs(pitch-key) > span:
                return False
        elif (hand == 'left') != (pitch < key):
            return False
    return True


def _preserved_hands(notes, span, capacity, bounds):
    # Released notes cannot affect later choices, so keep one path per held chord.
    paths = {(): None}
    for a,b,pitch,part,e in notes:
        choices = {}
        if bounds[0] <= pitch <= bounds[1]:
            for active, path in paths.items():
                held = tuple((end,key,side) for end,key,side in active if a < end)
                keys = [(key,side) for _,key,side in held]
                for hand in _hands(pitch):
                    if _key_fits(keys, pitch, hand, span, capacity):
                        choices.setdefault((*held,(b,pitch,hand)), (e['id'],hand,path))
        if not choices:
            return None, dict(part=part, event=e['id'], start=pair(a), end=pair(b), concert=pitch,
                              kind='range' if not bounds[0] <= pitch <= bounds[1] else 'hand_conflict')
        paths = choices
    hands = {}
    path = next(iter(paths.values()))
    while path:
        event, hand, path = path
        hands[event] = hand
    return hands, None


def _keyboard_plan(data, score, assignment, model, player, report):
    lanes = {}
    ids = {e['id'] for line in score['voices'] for e in line}
    performance = data.get('performance', {})

    def gap(line, duration):
        if duration:
            name = f'keyboard:rest:{len(ids)}'
            while name in ids:
                name += '_'
            ids.add(name)
            line.append(dict(id=name, pitch=None, duration=pair(duration)))

    for (a,b,concert,part,e), (pitch,hand) in assignment:
        targets = (f'{hand}{i}' for i in range(1, report['hand_capacity']+1))
        target = next(name for name in targets if name not in lanes or lanes[name][0] <= a)
        stop, line, _ = lanes.get(target, (q(0), [], hand))
        gap(line, a-stop)
        octaves = (pitch-concert)//12
        item = dict(e, pitch=dict(e['pitch'], octave=e['pitch']['octave']+octaves))
        if part in performance.get('velocity', {}):
            item['velocity'] = performance['velocity'][part]
        if 'velocity' in item and (type(item['velocity']) != int or not 1 <= item['velocity'] <= 127):
            raise ValueError('invalid keyboard note velocity')
        line.append(item)
        lanes[target] = b, line, hand
        report['kept'].append(dict(part=part, event=e['id'], start=pair(a), end=pair(b), concert=concert,
                                   target=target, hand=hand, pitch=pitch, octaves=octaves))
    meters = data.get('meters', [])
    changes = {i: m for i,m in enumerate(meters) if i and m != meters[i-1]}
    plan = Plan(key=data['key'], meter=data['meter'], sections=data['sections'], meter_changes=changes,
                pickup=data.get('pickup'), parts={name: model['range'] for name in lanes}).tempo(data['bpm'])
    assignments = {}
    for name,(stop,line,hand) in lanes.items():
        gap(line, boundary(data, data['bars'])-stop)
        plan = plan.bind(name, score=dict(version=1, voices=[line]))
        assignments[name] = dict(instrument='piano', player=player, hand=hand)
    plan = plan.ensemble(assignments, registry={'piano': model})
    if performance:
        pedals = list(performance.get('sustain', {}).values())
        if pedals and any(spans != pedals[0] for spans in pedals[1:]):
            raise ValueError('keyboard reduction needs a single shared pedal schedule')
        sustain = {player: pedals[0]} if pedals else None
        plan = plan.perform(**dict(performance, velocity={}, sustain=sustain))
    return plan


def keyboard_reduction(plan, score, *, preserve=(), hand_span=12, hand_capacity=5, max_octaves=2, player='piano',
                       harmony=None):
    data = plan.data
    if isinstance(preserve, str):
        preserve = [preserve]
    if (not isinstance(preserve, (tuple,list,set)) or any(p not in data['names'] for p in preserve)
            or not isinstance(player, str) or not player or type(hand_span) != int or hand_span < 1
            or type(hand_capacity) != int or not 1 <= hand_capacity <= 5
            or type(max_octaves) != int or not 0 <= max_octaves <= 10):
        raise ValueError('invalid keyboard parts, player, hand limits or octave displacement')
    required = set(preserve) | {p for p,fields in data['locks'].items() if fields}
    drums = set(data.get('drum_parts', [])) | {p for p,row in data.get('ensemble', {}).items()
                                              if row['model']['family'] == 'percussion'}
    notes = _keyboard_notes(plan, data, score, harmony)
    if data['edit']:
        from .generator_check import edit_fields
        required.update(part for a, b, _, part, _ in notes
                        if not {'onset', 'duration', 'pitch', 'rest'} <= edit_fields(data, part, a, b))
    model = dict(_MODELS['piano'], hand_span=hand_span, polyphony=2*hand_capacity)
    lo, hi = model['range']
    report = dict(status='infeasible_in_domain', source_sha256=c.digest(score), player=player,
                  preserve=sorted(required), hand_span=hand_span, hand_capacity=hand_capacity,
                  max_octaves=max_octaves, kept=[], omitted=[])
    for a,b,key,part,e in notes:
        if part in drums and part in required:
            return None, dict(report, conflict=dict(kind='preserved_percussion', part=part, event=e['id'],
                                                   start=pair(a), end=pair(b), concert=key))
    fixed = [note for note in notes if note[3] not in drums]
    hands, conflict = _preserved_hands(fixed, hand_span, hand_capacity, model['range'])
    if conflict:
        fixed = [note for note in fixed if note[3] in required]
        hands, conflict = _preserved_hands(fixed, hand_span, hand_capacity, model['range'])
        if conflict:
            return None, dict(report, conflict=conflict)

    # Reserve the entire sounding interval, including protected attacks after an optional onset.
    points = sorted({t for a,b,*_ in notes for t in (a,b)})
    index = {t:i for i,t in enumerate(points)}
    held = [[] for _ in points]
    placed = {}
    for a,b,key,_,e in fixed:
        choice = placed[e['id']] = (key, hands[e['id']])
        for row in held[index[a]:index[b]]:
            row.append(choice)
    shifts = sorted(range(-max_octaves, max_octaves+1), key=abs)
    for _, group in groupby(notes, key=lambda n:n[0]):
        chord = list(group)
        while chord:
            a,b,key,part,e = chord.pop(-1 if len(chord)%2 else 0)
            if e['id'] in placed:
                continue
            rows = held[index[a]:index[b]]
            pitches = [key+12*s for s in shifts if lo <= key+12*s <= hi]
            choice = None if part in drums else next(((p,h) for p in pitches for h in _hands(p)
                if all(_key_fits(row,p,h,hand_span,hand_capacity) for row in rows)), None)
            if choice is None:
                reason = 'percussion' if part in drums else 'hand_conflict' if pitches else 'range'
                report['omitted'].append(dict(part=part, event=e['id'], start=pair(a), end=pair(b),
                                              concert=key, reason=reason))
                continue
            placed[e['id']] = choice
            for row in rows:
                row.append(choice)
    if not placed:
        return None, dict(report, conflict=dict(kind='player_inactive'))
    assignment = [(n, placed[n[4]['id']]) for n in notes if n[4]['id'] in placed]
    reduced = _keyboard_plan(data, score, assignment, model, player, report)
    report['status'] = 'feasible'
    return reduced, report


def validate_ensemble(data):
    rows = data['ensemble']
    if set(rows) != set(data['names']) or 'orchestra' in data:
        raise ValueError('inconsistent ensemble')
    models = {}
    delays = {}
    for entry in rows.values():
        m, name, hand = entry['model'], entry['instrument'], entry['hand']
        if (set(m) != set(_MODELS['violin']) or not isinstance(name,str) or not name
                or models.setdefault(name,m) != m or not isinstance(entry['player'],str) or not entry['player']
                or not isinstance(m['family'],str) or not m['family'] or not isinstance(m['unmodeled'],list)
                or not isinstance(m['techniques'],list) or entry['technique'] not in m['techniques']
                or (hand not in ('left','right') if m['hand_span'] is not None else hand is not None)):
            raise ValueError('invalid player, hand, instrument or technique')
        if 'change_ms' in entry:
            delay = entry['change_ms']
            if (data['version']<2 or data.get('window_proof')!=1 or type(delay)!=int or delay<0
                    or delays.setdefault(entry['player'],delay)!=delay):
                raise ValueError('expected one nonnegative change_ms per player')
        lo, hi = m['range']
        v, w = m['dynamics']
        shift = m['written_shift']
        if (any(type(x) != int for x in (lo,hi,v,w,shift,m['polyphony'],m['program']))
                or not 0 <= lo <= hi <= 127 or not 0 <= lo+shift <= hi+shift <= 127
                or not 1 <= v <= w <= 127 or m['polyphony'] < 1 or not 0 <= m['program'] <= 127
                or any(x is not None and (type(x) != int or x < 1) for x in (m['hand_span'],m['breath_seconds']))):
            raise ValueError('invalid instrument limits')


def parts(data):
    return [dict(name=entry['instrument'], player=entry['player'], hand=entry['hand'],
                 technique=entry['technique'], drums=entry['model']['family']=='percussion', **entry['model'])
            for p in data['names'] for entry in [data['ensemble'][p]]]


def validate_performance(data):
    cfg = data['performance']
    end = boundary(data,data['bars'])
    if (type(cfg['seed'])!=int or type(cfg['jitter_ms'])!=int or cfg['jitter_ms']<0
            or any(p not in data['names'] or type(v)!=int or not 1<=v<=127 for p,v in cfg['velocity'].items())
            or any(not 0<=q(t)<=end for t in cfg['cues'])):
        raise ValueError('invalid performance seed, jitter, velocity or cue')
    for player, spans in cfg.get('sustain', {}).items():
        models = [row['model'] for row in data.get('ensemble', {}).values() if row['player'] == player]
        if not spans or not models or any('pedal' not in m['techniques'] for m in models):
            raise ValueError('sustain requires a player with a damper pedal')
        previous = q(0)
        for a, b in spans:
            if not previous <= q(a) < q(b) <= end:
                raise ValueError('expected ordered nonoverlapping sustain intervals inside score')
            previous = q(b)
    previous = q(0)
    for time,bpm in cfg['tempi']:
        if type(bpm)!=int or bpm<=0 or not previous<q(time)<end:
            raise ValueError('expected increasing tempo change positions inside score')
        previous = q(time)


def performance_times(data, lines):
    cfg = data.get('performance',{})
    changes = {q(t):bpm for t,bpm in cfg.get('tempi',[])}
    fixed = {q(0),boundary(data,data['bars']),*changes,*map(q,cfg.get('cues',[]))}
    fixed.update(q(t) for intervals in cfg.get('sustain', {}).values() for span in intervals for t in span)
    if 'media' in data:
        from .generator_structure import section_span
        fixed.update(q(mark['beat']) for mark in data['media']['cues'])
        for edge in data['media']['edges']:
            for section in edge:
                fixed.update(section_span(data,section))
    points = sorted(fixed | {t for line in lines.values() for a,b,_ in line for t in (a,b)})
    seconds = [q(0)]
    bpm = data['bpm']
    for a,b in zip(points,points[1:]):
        bpm = changes.get(a,bpm)
        seconds.append(seconds[-1]+(b-a)*60/bpm)
    result = dict(zip(points,seconds))
    bound = cfg.get('jitter_ms',0)
    for i,t in enumerate(points):
        if t in fixed or not bound:
            continue
        sample = int(c.digest([cfg['seed'],pair(t)])[:16],16)%(2*bound+1)-bound
        limit = min(seconds[i]-seconds[i-1],seconds[i+1]-seconds[i])/3
        result[t] += max(-limit,min(limit,q(sample)/1000))
    return result


def instrument_changes(data, lines, times):
    delays = {cfg['player']:cfg['change_ms'] for cfg in data['ensemble'].values() if 'change_ms' in cfg}
    if not delays:
        return
    grouped = defaultdict(list)
    for part,cfg in data['ensemble'].items():
        if cfg['player'] in delays:
            grouped[cfg['player']].extend((a,b,cfg['instrument'],part) for a,b,x in lines[part] if x)
    for player,events in grouped.items():
        previous = None
        for a,b,name,part in sorted(events):
            if previous is not None and previous[1]!=name:
                end,old,source = previous
                gap = (times[a]-times[end])*1000
                yield dict(player=player,from_part=source,to_part=part,from_instrument=old,to_instrument=name,
                           stop=pair(end),start=pair(a),available_ms=pair(gap),required_ms=delays[player],
                           valid=gap>=delays[player])
            if previous is None or b>previous[0]:
                previous = b,name,part


def workloads(data, lines, times):
    limits = data.get('workloads')
    if not limits:
        return {}
    grouped = defaultdict(list)
    for part, cfg in data['ensemble'].items():
        player = cfg['player']
        if player in limits:
            grouped[player].extend((times[a]*1000, times[b]*1000) for a, b, x in lines[part] if x)
    result = {}
    for player, limit in limits.items():
        spans = []
        for a, b in sorted(grouped[player]):
            if spans and a <= spans[-1][1]:
                spans[-1] = spans[-1][0], max(spans[-1][1], b)
            else:
                spans.append((a, b))
        first = 0
        total = peak = start = stop = q(0)
        # Between successive stops, the occupied duration can only decrease during gaps and increase during playing.
        for a, b in spans:
            total += b-a
            left = max(q(0), b-limit['window_ms'])
            while spans[first][1] <= left:
                total -= spans[first][1]-spans[first][0]
                first += 1
            active = total - max(q(0), left-spans[first][0])
            if active > peak:
                peak, start, stop = active, left, b
        result[player] = dict(start_ms=pair(start), stop_ms=pair(stop), active_ms=pair(peak),
                              valid=peak <= limit['max_active_ms'], **limit)
    return result


def path_playability(data, lines, times):
    from .generator_structure import section_span
    route = {part: [] for part in lines}
    clock = {}
    beat = seconds = q(0)
    steps = []
    boundaries = []
    for index, section in enumerate(data['media']['path']):
        start, end = section_span(data, section)
        shift = beat - start
        steps.append((seconds, seconds + times[end] - times[start], index, section))
        for part, line in lines.items():
            for a, b, event in line:
                if b <= start or a >= end:
                    continue
                if event and (a < start or b > end):
                    boundaries.append(dict(kind='path_boundary', part=part, player=data['ensemble'][part]['player'],
                                           steps=[dict(index=index, section=section)], event=event, valid=False))
                    continue
                a, b = max(start, a), min(end, b)
                route[part].append((a + shift, b + shift, event))
                clock[a + shift] = seconds + times[a] - times[start]
                clock[b + shift] = seconds + times[b] - times[start]
        beat += end - start
        seconds += times[end] - times[start]
    invalid_parts = {row['part'] for row in boundaries}
    invalid_players = {row['player'] for row in boundaries}
    checks = [dict(kind='path_workload', player=player, **row)
              for player, row in workloads(data, route, clock).items() if player not in invalid_players]
    checks.extend(dict(kind='path_instrument_change', **row) for row in instrument_changes(data, route, clock)
                  if row['from_part'] not in invalid_parts and row['to_part'] not in invalid_parts)
    players = defaultdict(list)
    for part, cfg in data['ensemble'].items():
        players[cfg['player']].extend((a, b, part) for a, b, event in route[part] if event)
    for player, notes in players.items():
        if player in invalid_players:
            continue
        last = instrument = None
        for a, b, part in sorted(notes):
            cfg = data['ensemble'][part]
            if instrument != cfg['instrument'] or a > last:
                start, last, instrument = a, b, cfg['instrument']
            last = max(last, b)
            limit = cfg['model']['breath_seconds']
            if limit is None:
                continue
            elapsed = clock[b] - clock[start]
            checks.append(dict(kind='path_breath', part=part, player=player, start=pair(start), stop=pair(b),
                               seconds=pair(elapsed), limit=limit, valid=elapsed <= limit))
    for row in checks:
        if row['valid']:
            continue
        if row['kind'] == 'path_workload':
            a, b = q(row['start_ms']) / 1000, q(row['stop_ms']) / 1000
        elif row['kind'] == 'path_instrument_change':
            a, b = clock[q(row['stop'])], clock[q(row['start'])]
        else:
            a, b = clock[q(row['start'])], clock[q(row['stop'])]
        row['window_seconds'] = [pair(a), pair(b)]
        row['steps'] = [dict(index=i, section=name) for x, y, i, name in steps if x < b and a < y]
    return boundaries + checks


def constraints(data, lines):
    times = performance_times(data, lines)
    for player, load in workloads(data, lines, times).items():
        yield 'workload:'+player, [], lambda ok=load['valid']: ok
    for change in instrument_changes(data, lines, times):
        yield 'instrument_change:'+change['player'], [], lambda ok=change['valid']: ok
    grouped = defaultdict(list)
    for part, cfg in data['ensemble'].items():
        model = cfg['model']
        lo, hi = model['range']
        active = [(a,b,x) for a,b,x in lines[part] if x]
        yield 'player_active:'+part, [], lambda ok=bool(active): ok
        for a,b,x in active:
            yield 'player_range:'+part, [x], lambda k,l=lo,h=hi: l <= k <= h
            grouped[cfg['player']].append((a,b,x,cfg))
    for player, row in grouped.items():
        held = []
        start = previous_end = previous_name = None
        for a,b,x,cfg in sorted(row, key=lambda e: e[:3]):
            held = [e for e in held if e[0] > a]
            model, name, hand = cfg['model'], cfg['instrument'], cfg['hand']
            if any(e[2]['instrument'] != name for e in held):
                yield 'player_conflict:'+player, [], lambda: False
            held.append((b,x,cfg))
            yield 'polyphony:'+player, [], lambda ok=len(held)<=model['polyphony']: ok
            if model['hand_span'] is not None:
                same = [y for _,y,c in held if c['hand']==hand]
                yield 'hand_capacity:'+player, [], lambda ok=len(same)<=5: ok
                for y in same[:-1]:
                    yield 'hand_span:'+player, [y,x], lambda u,v,s=model['hand_span']: abs(u-v)<=s
            if name != previous_name or a > previous_end:
                start,previous_end = a,b
            previous_end,previous_name = max(previous_end,b),name
            if model['breath_seconds'] is not None:
                elapsed = times[b] - times[start]
                ok = elapsed <= model['breath_seconds']
                yield 'breath:'+player, [], lambda valid=ok: valid


def written_notes(data, lines, issues):
    notes = []
    for part, cfg in data['ensemble'].items():
        m = cfg['model']
        lo, hi = m['dynamics']
        for a,b,e in lines[part]:
            if e['pitch'] is None:
                continue
            k = c._midi_pitch(e['pitch'])
            velocity = data.get('performance',{}).get('velocity',{}).get(part,e.get('velocity',64))
            if type(velocity)!=int or not lo <= velocity <= hi:
                issues.append(dict(kind='dynamic_range', part=part, event=e['id'], velocity=velocity))
            notes.append(dict(part=part, player=cfg['player'], event=e['id'], start=pair(a), end=pair(b),
                              concert=k, written=k+m['written_shift'], velocity=velocity))
    return notes


def accompany(plan, voices, style, pattern):
    data = plan.data
    if isinstance(voices,str):
        voices = [voices]
    presets = dict(chord=[1], broken=[1,3,2,3], pedal=[1], pedal_bass=[1], rhythm=[1,0,1,1], bass=[1,3], drums=[36,42,38,42])
    if style not in presets or not voices or len(set(voices)) != len(voices):
        raise ValueError('invalid accompaniment style or voices')
    order = presets[style] if pattern is None else list(pattern)
    if style in ('pedal','pedal_bass') and order != [1]:
        raise ValueError('pedal sustains the first root')
    chord_width = min(len(tones(data,i,s)) for i,row in enumerate(track(data)) for s in row['choices'])
    if not order or any(type(i)!=int or (i and not (35<=i<=81 if style=='drums' else 1<=i<=chord_width)) for i in order):
        raise ValueError('invalid accompaniment pattern')
    if style != 'chord' and len(voices)!=1:
        raise ValueError('one voice per pattern required')
    if style == 'chord' and any(n and n+len(voices)-1 > chord_width for n in order):
        raise ValueError('accompaniment exceeds available chord width')
    for i,part in enumerate(voices):
        events = []
        if style in ('pedal','pedal_bass'):
            plan = plan.line(part,[Note(Relative('chord',1),boundary(data,data['bars']))])
            return plan._update(pedal_bass=part) if style == 'pedal_bass' else plan
        for span in track(data):
            duration = (q(span['end']) - q(span['start'])) / len(order)
            for n in order:
                if not n:
                    events.append(Rest(duration))
                elif style == 'drums':
                    events.append(Note(n,duration))
                else:
                    events.append(Note(Relative('chord',n+i),duration))
        plan = plan.drum_line(part,events) if style == 'drums' else plan.line(part,events)
    return plan
