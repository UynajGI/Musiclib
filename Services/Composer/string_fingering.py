from fractions import Fraction

from . import composer as c
from .ensemble import performance_times
from .generator_plan import boundary, pair


def _notes(data, score, player):
    c.validate_score(score)
    if any(not e.get('id') for voice in score['voices'] for e in voice):
        raise ValueError('missing event id')
    c.score_events(score)
    lines = {p: c._time_voice(v) for p, v in zip(data['names'], score['voices'], strict=True)}
    end = boundary(data, data['bars'])
    if any(line[-1][1] != end for line in lines.values()):
        raise ValueError('score duration differs from plan')
    return _sounding_notes(data, lines, player)


def _instrument(data, player):
    parts = {p: row for p, row in data.get('ensemble', {}).items() if row['player'] == player}
    if len({row['instrument'] for row in parts.values()}) != 1:
        raise ValueError('expected one instrument for the selected player')
    model = next(iter(parts.values()))['model']
    if model['family'] not in ('strings', 'guitar', 'bass'):
        raise ValueError('expected a string instrument')
    return parts, model


def _sounding_notes(data, lines, player):
    parts, model = _instrument(data, player)
    clock = performance_times(data, lines)
    notes = []
    for part in parts:
        for a, b, event in lines[part]:
            if event.get('tie'):
                raise ValueError('merge tied segments before fingering')
            if event['pitch'] is not None:
                notes.append((clock[a] * 1000, clock[b] * 1000, event['id'], c._midi_pitch(event['pitch'])))
    return sorted(notes), model


def _placements(tuning, positions, finger_offsets):
    options: dict[int, list[tuple[int, int, int]]] = {}
    for string, pitch in enumerate(tuning, 1):
        options.setdefault(pitch, []).append((string, 0, 0))
        for position in positions:
            for finger, offset in enumerate(finger_offsets, 1):
                options.setdefault(pitch + position + offset, []).append((string, position, finger))
    return options


def _domains(notes, model, options, assignment):
    if assignment is not None and (not isinstance(assignment, dict) or set(assignment) != {e for _, _, e, _ in notes}):
        raise ValueError('expected one fingering per sounding event')
    lo, hi = model['range']
    for _, _, event, pitch in notes:
        choices = options.get(pitch, []) if lo <= pitch <= hi else []
        if assignment is None:
            yield choices
            continue
        row = assignment[event]
        if (not isinstance(row, dict) or set(row) != {'string', 'position', 'finger'}
                or any(type(v) is not int for v in row.values())):
            raise ValueError('expected integer string, position and finger')
        value = row['string'], row['position'], row['finger']
        yield [value] if value in choices else []


def _conflict(held, choice, capacity, max_stopped):
    string, position, finger = choice
    if len(held) >= capacity:
        return 'polyphony'
    if any(s == string for _, (s, _, _) in held):
        return 'string_busy'
    if not finger:
        return None
    stopped = [(p, f) for _, (_, p, f) in held if f]
    if len(stopped) >= max_stopped:
        return 'max_stopped'
    if any(p != position for p, _ in stopped):
        return 'position_conflict'
    if any(f == finger for _, f in stopped):
        return 'finger_busy'
    return None


def _validate(tuning, positions, finger_offsets, shift_ms, max_stopped, max_nodes):
    for values in (tuning, positions, finger_offsets):
        if (not isinstance(values, (tuple, list)) or not values
                or any(type(n) is not int or not 0 <= n <= 127 for n in values)):
            raise ValueError('expected nonempty integer string and hand parameters')
    if (0 in positions or len(set(positions)) != len(positions) or finger_offsets[0] != 0
            or sorted(set(finger_offsets)) != list(finger_offsets)
            or type(max_stopped) is not int or not 0 <= max_stopped <= len(finger_offsets)
            or type(shift_ms) is not int or shift_ms < 0 or type(max_nodes) is not int or max_nodes < 1):
        raise ValueError('invalid position, finger offsets, stopping limit, shift time or search budget')


def validate_fingerings(data):
    players = data['fingerings']
    if data['version'] < 2 or not isinstance(players, dict) or not players:
        raise ValueError('expected fingering settings per player')
    fields = {'tuning', 'positions', 'finger_offsets', 'shift_ms', 'max_stopped', 'max_nodes'}
    for player, settings in players.items():
        _instrument(data, player)
        if not isinstance(settings, dict) or set(settings) != fields:
            raise ValueError('invalid fingering settings')
        _validate(**settings)


def playable_pitches(settings):
    if not settings['max_stopped']:
        return set(settings['tuning'])
    return set(_placements(settings['tuning'], settings['positions'], settings['finger_offsets']))


def check_fingerings(data, lines):
    reports = {}
    for player, settings in data['fingerings'].items():
        notes, model = _sounding_notes(data, lines, player)
        reports[player] = _assign(notes, model, player, None, **settings)
    return reports


def string_fingering(plan, score, *, player, tuning, positions, finger_offsets, shift_ms, max_stopped,
                     assignment=None, max_nodes=50000):
    _validate(tuning, positions, finger_offsets, shift_ms, max_stopped, max_nodes)
    notes, model = _notes(plan.data, score, player)
    return _assign(notes, model, player, assignment, tuning, positions, finger_offsets, shift_ms, max_stopped, max_nodes)


def _assign(notes, model, player, assignment, tuning, positions, finger_offsets, shift_ms, max_stopped, max_nodes):
    domains = list(_domains(notes, model, _placements(tuning, positions, finger_offsets), assignment))
    report = dict(player=player, status='infeasible_in_domain', nodes=0, assignment=None, shifts=[])
    if not notes:
        return dict(report, conflict=dict(kind='player_inactive'))
    for (_, _, event, pitch), choices in zip(notes, domains, strict=True):
        if not choices:
            return dict(report, conflict=dict(kind='unplayable_pitch', event=event, concert=pitch))

    path: list[tuple[str, dict, dict | None]] = []
    held_notes: list[tuple[Fraction, tuple[int, int, int]]] = []
    stack = [(iter(domains[0]), held_notes, 0, Fraction(0))]
    while stack:
        choices, held, previous, release = stack[-1]
        choice = next(choices, None)
        if choice is None:
            stack.pop()
            if path:
                path.pop()
            continue
        if report['nodes'] >= max_nodes:
            return dict(report, status='budget_exhausted')
        report['nodes'] += 1
        start, stop, event, _ = notes[len(path)]
        string, position, finger = choice
        reason = _conflict(held, choice, model['polyphony'], max_stopped)
        if reason:
            conflict = dict(kind=reason, event=event)
            continue
        shift = None
        if position and previous and position != previous:
            shift = dict(event=event, from_position=previous, to_position=position,
                         available_ms=pair(start - release), required_ms=shift_ms)
            if start - release < shift_ms:
                conflict = dict(kind='shift_time', **shift)
                continue
        path.append((event, dict(string=string, position=position, finger=finger), shift))
        if len(path) == len(notes):
            return dict(report, status='feasible', assignment={e: value for e, value, _ in path},
                        shifts=[s for _, _, s in path if s])
        next_start = notes[len(path)][0]
        active = [(b, value) for b, value in [*held, (stop, choice)] if b > next_start]
        stack.append((iter(domains[len(path)]), active, position or previous,
                      max(stop, release) if finger else release))
    return dict(report, conflict=conflict)
