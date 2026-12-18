from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from heapq import heapify, heappop, heappush

from . import composer as c
from .generator import _bars
from .generator_check import verify_plan
from .generator_harmony import analyze, connects, harmony_parts, resolution, spelled
from .generator_plan import Note, Plan, event_data, q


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
    parts: tuple[str, ...]
    keys: tuple[str, ...]

    def apply_to(self, plan: Plan) -> Plan:
        """Fix the selected pitches in a new Plan. Use Composer.solve to check all constraints."""
        if not isinstance(plan, Plan):
            raise TypeError('expected a Composer Plan')
        if not self.feasible:
            raise ValueError('cannot apply an infeasible voicing')
        data = plan.data
        _check_parts(data, self.parts)
        if _harmony(data) != (self.spans, self.harmony, self.keys):
            raise ValueError('voicing requires matching harmony spans, chords and keys')
        chords = [analyze(k, s) for k, s in zip(self.keys, self.harmony, strict=True)]
        for part, line in zip(self.parts, self.pitches, strict=True):
            domains = _domains(data, part, self.spans, fixed=False)
            for item, domain, pitch, chord in zip(data['lines'][part], domains, line, chords, strict=True):
                if pitch not in domain:
                    raise ValueError(f'{part} voicing conflicts with a fixed pitch, domain or range')
                if 'pitch' not in item:
                    item.pop('domain', None)
                    item['pitch'] = spelled(chord, pitch)
        return Plan.restore(data)


def _check_parts(data, parts):
    if (not isinstance(parts, (tuple, list)) or len(parts) < 3 or not all(isinstance(p, str) for p in parts)
            or len(set(parts)) != len(parts) or not set(parts) <= set(harmony_parts(data))):
        raise ValueError('voicing requires at least three distinct harmonic parts')
    occupied = set(data['rhythms']) | {row['part'] for row in data.get('phrases', ())}
    occupied.update(row['part'] for row in data.get('textures', ()) if row['pattern'] or row['role'] == 'silent')
    if occupied.intersection(parts):
        raise ValueError('voicing conflicts with an existing rhythm source')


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


def _harmony(data):
    track = data.get('track')
    if not track or any(len(row['choices']) != 1 for row in track):
        raise ValueError('each harmony span must have one fixed chord')
    spans = tuple((q(row['start']), q(row['end'])) for row in track)
    labels = tuple(row['choices'][0] for row in track)
    return spans, labels, tuple(row['key'] for row in track)


_PLAIN_FIELDS = {'version', 'key', 'meter', 'width', 'sections', 'bars', 'names', 'parts', 'chords', 'lines',
                 'bpm', 'track', 'functional', 'meters', 'pickup', 'boundaries'}


def _project(data, parts):
    _check_parts(data, parts)
    ranges = {part: data['parts'][part] for part in parts}
    base = Plan(key=data['key'], meter=data['meter'], sections=data['sections'], parts=ranges).data
    base.update({k: data[k] for k in _PLAIN_FIELDS.intersection(data) - {'names', 'parts', 'lines'}})
    base['lines'] = {part: data['lines'][part] for part in parts if part in data['lines']}
    base.update(chorale=False, cadence=None)
    return Plan.restore(base)


def _prepare(data, fixed_outer):
    names = data['names']
    if (len(names) < 3 or fixed_outer != (names[0], names[-1])
            or any(data[key] for key in data.keys() - _PLAIN_FIELDS)):
        raise ValueError('expected a plain fixed-outer-voice plan without additional constraints')
    spans, labels, keys = _harmony(data)
    chords = [analyze(key, label) for key, label in zip(keys, labels, strict=True)]
    domains = [_domains(data, name, spans, fixed=name in fixed_outer) for name in names]
    candidates = [_voicings(chord, slot) for chord, slot in zip(chords, zip(*domains, strict=True), strict=True)]
    return spans, labels, keys, chords, candidates


def _merge_prefixes(incoming, prefixes, limit):
    # Each edge shifts all costs for its predecessor by the same amount.
    if limit == 1:
        yield min(incoming)
        return
    heapify(incoming)
    for _ in range(limit):
        if not incoming:
            break
        cost, row, rank = heappop(incoming)
        yield cost, row, rank
        paths = prefixes[row]
        if rank + 1 < len(paths):
            delta = paths[rank + 1][0] - paths[rank][0]
            heappush(incoming, (cost + delta, row, rank + 1))


def _shortest_paths(data, chords, candidates, metrics, omission_cost, limit):
    def penalty(chord, row):
        return omission_cost * len(set(chord['tones']).difference(p % 12 for p in row))

    # Paths ending at the same row have identical possible continuations.
    prefixes: dict[tuple[int, ...], list[tuple]] = {
        row: [(penalty(chords[0], row), row, None)] for row in candidates[0]
    }
    for index, rows in enumerate(candidates[1:], 1):
        before, now = chords[index - 1], chords[index]
        if data['functional'] and not connects(before, now):
            return
        layer: dict[tuple[int, ...], list[tuple]] = {}
        for current in rows:
            best = None
            incoming = []
            for previous, paths in prefixes.items():
                metrics['transition_checks'] += 1
                if not all(resolution(before, now, a, b, data['version'])
                           for a, b in zip(previous, current, strict=True)):
                    continue
                movement = sum(abs(a - b) for a, b in zip(previous[1:-1], current[1:-1], strict=True))
                edge = (paths[0][0] + movement, previous, 0)
                if limit > 1:
                    incoming.append(edge)
                elif best is None or edge < best:
                    best = edge
            if best is not None:
                cost, row, _ = best
                layer[current] = [(cost + penalty(now, current), current, prefixes[row][0])]
            elif incoming:
                extra = penalty(now, current)
                layer[current] = [(cost + extra, current, prefixes[row][rank])
                                  for cost, row, rank in _merge_prefixes(incoming, prefixes, limit)]
        if not layer:
            return
        prefixes = layer
    finals = [(paths[0][0], row, 0) for row, paths in prefixes.items()]
    for cost, row, rank in _merge_prefixes(finals, prefixes, limit):
        node = prefixes[row][rank]
        path = []
        while node is not None:
            _, current, node = node
            path.append(current)
        yield cost, tuple(zip(*reversed(path), strict=True))


def _realize(data, pitches, chords):
    voices = []
    for name, line in zip(data['names'], pitches, strict=True):
        items = ((i, j, item) for i, bar in enumerate(_bars(data, name)) for j, item in enumerate(bar))
        voice = []
        for (i, j, item), key, chord in zip(items, line, chords, strict=True):
            pitch = item['pitch'] if 'pitch' in item else spelled(chord, key)
            event = dict(id=item['id'] or f'g:{name}:{i}:{j}', pitch=pitch, duration=item['duration'])
            voice.append(item.get('fixed', event))
        voices.append(voice)
    actual = tuple(tuple(c._midi_pitch(event['pitch']) for event in voice) for voice in voices)
    if actual != pitches or any(a <= b for row in zip(*actual, strict=True) for a, b in zip(row, row[1:])):
        raise RuntimeError('inconsistent realized voicing')
    return dict(version=1, voices=voices)


def _results(plan, fixed_outer, require_complete, omission_cost, parts, limit):
    if not isinstance(plan, Plan):
        raise TypeError('expected a Composer Plan')
    if type(require_complete) is not bool:
        raise ValueError('require_complete must be a boolean')
    if type(omission_cost) is not int or omission_cost < 0:
        raise ValueError('omission_cost must be a nonnegative integer')
    if parts is not None:
        plan = _project(plan.data, parts)
    data = plan.data
    names = tuple(data['names'])
    spans, labels, keys, chords, candidates = _prepare(data, fixed_outer)
    if require_complete:
        for i, chord in enumerate(chords):
            required = set(chord['tones'])
            candidates[i] = [row for row in candidates[i] if {k % 12 for k in row} == required]
    metrics = dict(candidate_counts=list(map(len, candidates)), transition_checks=0,
                   require_complete=require_complete, omission_cost=omission_cost)
    if parts is not None:
        metrics['scope'] = 'selected_parts'
    empty = any(not row for row in candidates)
    solutions = () if empty else _shortest_paths(data, chords, candidates, metrics, omission_cost, limit)
    optimum = None
    for cost, pitches in solutions:
        if optimum is None:
            optimum = cost
        score = _realize(data, pitches, chords)
        evidence = verify_plan(plan, score, list(labels))
        if evidence['status'] != 'passed':
            raise RuntimeError('verify_plan rejected the voicing')
        omitted = sum(len(set(row['chord']) - {p % 12 for p in row['actual']}) for row in evidence['harmony'])
        movement = sum(abs(a - b) for line in pitches[1:-1] for a, b in zip(line, line[1:]))
        if require_complete and omitted:
            raise RuntimeError('incomplete realized chord')
        if cost != movement + omission_cost * omitted:
            raise RuntimeError('inconsistent realized voicing cost')
        status = 'optimal' if cost == optimum else 'alternative'
        yield VoicingResult(True, pitches, spans, labels, cost, score, evidence,
                            dict(metrics, status=status, composer_search_nodes=0,
                                 inner_motion=movement, omitted_tones=omitted), names, keys)
    if optimum is None:
        reason = 'empty_harmonic_domain' if empty else 'no_resolved_path'
        yield VoicingResult(False, (), spans, labels, None, None, None,
                            dict(metrics, status='infeasible', reason=reason), names, keys)


def solve(plan: Plan, *, fixed_outer: tuple[str, str], require_complete: bool = False,
          omission_cost: int = 0, parts: tuple[str, ...] | None = None) -> VoicingResult:
    """Minimize inner motion and omissions. Explicit parts select a high-to-low subproblem
    whose feasibility and evidence exclude other voices and project-level constraints.
    """
    return next(_results(plan, fixed_outer, require_complete, omission_cost, parts, 1))


def voicing_options(plan: Plan, *, fixed_outer: tuple[str, str], limit: int = 8,
                    require_complete: bool = False, omission_cost: int = 0,
                    parts: tuple[str, ...] | None = None) -> Iterator[VoicingResult]:
    """Yield up to limit feasible voicings by cost, breaking ties from the last span backwards.
    With explicit parts, check project constraints separately via Composer.solve(option.apply_to(plan)).
    """
    if type(limit) is not int or limit < 1:
        raise ValueError('limit must be a positive integer')
    results = _results(plan, fixed_outer, require_complete, omission_cost, parts, limit)
    return (result for result in results if result.feasible)
