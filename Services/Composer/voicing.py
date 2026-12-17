from dataclasses import dataclass
from fractions import Fraction

from . import composer as c
from .generator import solve as composer_solve
from .generator_check import verify_plan
from .generator_harmony import analyze, connects, resolution
from .generator_plan import Note, Plan, event_data, q
from .generator_rules import music_rule


@dataclass(frozen=True)
class VoicingResult:
    feasible: bool
    pitches: tuple[tuple[int, ...], ...]
    spans: tuple[tuple[Fraction, Fraction], ...]
    harmony: tuple[str, ...]
    cost: int | None
    score: dict | None
    evidence: dict | None
    metrics: dict


def _domains(data, part, spans, *, fixed):
    line = data['lines'].get(part)
    if line is None and not fixed:
        line = [event_data(Note(None, end - start)) for start, end in spans]
        data['lines'][part] = line
    if not line or len(line) != len(spans):
        raise ValueError(f'{part} requires one event per harmony span')
    low, high = data['parts'][part]
    result = []
    for event, (start, end) in zip(line, spans, strict=True):
        if event['rest'] or 'relative' in event or q(event['duration']) != end - start:
            raise ValueError(f'{part} needs one pitched event aligned with each harmony span')
        if 'pitch' in event:
            pitches = (c._midi_pitch(event['pitch']),)
        else:
            pitches = tuple(sorted(set(event.get('domain', range(low, high + 1)))))
        if fixed and len(pitches) != 1:
            raise ValueError(f'{part} must be fixed to one pitch per harmony span')
        result.append(tuple(p for p in pitches if low <= p <= high))
    return result


def _voicings(chord, domains):
    if not domains[0] or not domains[-1]:
        return []
    top, bottom = domains[0][0], domains[-1][0]
    if top % 12 not in chord['tones'] or bottom % 12 != chord['bass']:
        return []
    rows: list[tuple[int, ...]] = [(top,)]
    for domain in domains[1:-1]:
        tones = [p for p in domain if p > bottom and p % 12 in chord['tones']]
        rows = [(*row, p) for row in rows for p in tones if row[-1] > p]
    return [(*row, bottom) for row in rows]


def _prepare(data, fixed_outer):
    names = data['names']
    fields = {'version', 'key', 'meter', 'width', 'sections', 'bars', 'names', 'parts', 'chords', 'lines',
              'bpm', 'track', 'functional', 'meters', 'pickup', 'boundaries'}
    if (len(names) < 3 or fixed_outer != (names[0], names[-1])
            or any(data[key] for key in data.keys() - fields)):
        raise ValueError('expected a plain fixed-outer-voice plan without additional constraints')
    track = data.get('track')
    if not track or any(len(row['choices']) != 1 for row in track):
        raise ValueError('each harmony span must have one fixed chord')
    spans = tuple((q(row['start']), q(row['end'])) for row in track)
    labels = tuple(row['choices'][0] for row in track)
    chords = [analyze(row['key'], label) for row, label in zip(track, labels, strict=True)]
    domains = [_domains(data, name, spans, fixed=name in fixed_outer) for name in names]
    candidates = [_voicings(chord, slot) for chord, slot in zip(chords, zip(*domains, strict=True), strict=True)]
    return spans, labels, chords, candidates


def _shortest_path(data, chords, candidates, metrics, omission_cost):
    def penalty(chord, row):
        return omission_cost * len(set(chord['tones']).difference(p % 12 for p in row))

    costs = {row: penalty(chords[0], row) for row in candidates[0]}
    parents = []
    for index, rows in enumerate(candidates[1:], 1):
        before, now = chords[index - 1], chords[index]
        if data['functional'] and not connects(before, now):
            return None
        best: dict[tuple[int, ...], tuple[int, tuple[int, ...]]] = {}
        for current in rows:
            for previous, cost in costs.items():
                metrics['transition_checks'] += 1
                if not all(resolution(before, now, a, b, data['version'])
                           for a, b in zip(previous, current, strict=True)):
                    continue
                movement = sum(abs(a - b) for a, b in zip(previous[1:-1], current[1:-1], strict=True))
                edge = (cost + movement, previous)
                if current not in best or edge < best[current]:
                    best[current] = edge
        if not best:
            return None
        parents.append({row: previous for row, (_, previous) in best.items()})
        costs = {row: cost + penalty(now, row) for row, (cost, _) in best.items()}
    cost, last = min((value, row) for row, value in costs.items())
    path = [last]
    for layer in reversed(parents):
        path.append(layer[path[-1]])
    return cost, tuple(zip(*reversed(path), strict=True))


def _realize(data, pitches):
    names = data['names']
    for name, line in zip(names, pitches, strict=True):
        for event, pitch in zip(data['lines'][name], line, strict=True):
            if 'pitch' not in event:
                event['domain'] = [pitch]
    data['rules'] = [music_rule(f'order-{i}', 'vertical', high, low, allowed=range(1, 128))
                     for i, (high, low) in enumerate(zip(names, names[1:]))]
    search = composer_solve(Plan.restore(data), seed=0, order='left_to_right', max_solutions=1)
    if not search.feasible:
        raise RuntimeError('Composer rejected the optimal voicing: ' + search.record['stop'])
    score = search.candidates[0].score
    actual = tuple(tuple(c._midi_pitch(event['pitch']) for event in voice) for voice in score['voices'])
    if actual != pitches:
        raise RuntimeError('Composer changed an optimized pitch')
    return score, search.record['nodes']


def solve(plan: Plan, *, fixed_outer: tuple[str, str], require_complete: bool = False,
          omission_cost: int = 0) -> VoicingResult:
    """Minimize inner semitone motion plus penalties for omitted chord tones."""
    if not isinstance(plan, Plan):
        raise TypeError('expected a Composer Plan')
    if type(require_complete) is not bool:
        raise ValueError('require_complete must be a boolean')
    if type(omission_cost) is not int or omission_cost < 0:
        raise ValueError('omission_cost must be a nonnegative integer')
    data = plan.data
    spans, labels, chords, candidates = _prepare(data, fixed_outer)
    if require_complete:
        for i, chord in enumerate(chords):
            required = set(chord['tones'])
            candidates[i] = [row for row in candidates[i] if {k % 12 for k in row} == required]
    metrics = dict(candidate_counts=list(map(len, candidates)), transition_checks=0,
                   require_complete=require_complete, omission_cost=omission_cost)
    empty = any(not row for row in candidates)
    solution = None if empty else _shortest_path(data, chords, candidates, metrics, omission_cost)
    if solution is None:
        reason = 'empty_harmonic_domain' if empty else 'no_resolved_path'
        return VoicingResult(False, (), spans, labels, None, None, None,
                             dict(metrics, status='infeasible', reason=reason))
    cost, pitches = solution
    score, nodes = _realize(data, pitches)
    evidence = verify_plan(plan, score, list(labels))
    if evidence['status'] != 'passed':
        raise RuntimeError('verify_plan rejected the optimal voicing')
    omitted = sum(len(set(row['chord']) - {p % 12 for p in row['actual']}) for row in evidence['harmony'])
    movement = sum(abs(a - b) for line in pitches[1:-1] for a, b in zip(line, line[1:]))
    if require_complete and omitted:
        raise RuntimeError('incomplete realized chord')
    if cost != movement + omission_cost * omitted:
        raise RuntimeError('inconsistent realized voicing cost')
    return VoicingResult(True, pitches, spans, labels, cost, score, evidence,
                         dict(metrics, status='optimal', composer_search_nodes=nodes,
                              inner_motion=movement, omitted_tones=omitted))
