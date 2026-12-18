from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import accumulate

from . import composer as c
from .generator import solve as realize
from .generator_check import verify_plan
from .generator_plan import Note, Plan, Rest, pair, q


@dataclass(frozen=True)
class Canon:
    counts: tuple[int, int] = (17, 15)
    ranges: tuple[tuple[int, int], tuple[int, int]] = ((53, 67), (53, 72))
    delay: int = 16
    transpose: int = 0
    imitate: int = 10

    def __post_init__(self):
        if (len(self.counts) != 2 or len(self.ranges) != 2 or type(self.delay) != int or self.delay <= 0
                or type(self.transpose) != int or type(self.imitate) != int or self.imitate < 1
                or any(type(n) != int or not max(3, self.imitate) <= n <= 64 for n in self.counts)
                or any(type(a) != int or type(b) != int or not 0 <= a <= b <= 127 for a, b in self.ranges)):
            raise ValueError('invalid two-voice canon parameters')


@dataclass(frozen=True)
class CanonResult:
    status: str
    nodes: int
    rhythms: int
    score: dict | None
    evidence: dict | None
    plan: Plan | None = None

    def apply_to(self, plan: Plan, parts: tuple[str, str], *, beats=None) -> Plan:
        if not isinstance(plan, Plan):
            raise TypeError('expected a Composer Plan')
        if (self.status != 'solved' or self.plan is None or self.score is None or not self.evidence
                or self.evidence.get('status') != 'passed'
                or self.evidence.get('score_sha256') != c.digest(self.score)
                or self.evidence.get('plan_sha256') != c.digest(self.plan.data)):
            raise ValueError('expected a solved canon with matching evidence')
        data = plan.data
        if beats is not None and data['edit'] and isinstance(parts, (tuple, list)):
            for part, row in zip(data['names'], data['edit']['score']['voices'], strict=True):
                if part in parts and part not in data['lines']:
                    data['lines'][part] = [dict(id=e['id'], pitch=e['pitch'], duration=e['duration'],
                                                rest=e['pitch'] is None) for e in row]
            plan = Plan.restore(data)
        plan._check_rhythm_parts(parts, 2, beats)
        if beats is None and (data['edit'] or any(data['locks'].get(p) for p in parts)):
            raise ValueError('locked canon parts require a writable edit window')
        start, stop = (q(0), plan.boundaries[-1]) if beats is None else tuple(map(q, beats))
        if stop - start != self.plan.boundaries[-1]:
            raise ValueError('canon length must match the target window exactly')

        source = self.plan.data
        parent = data['edit']['parent'] if data['edit'] else None
        revision = c.digest([parent, parts, pair(start), pair(stop), self.evidence['score_sha256']])
        for voice, (part, name, row) in enumerate(zip(parts, source['names'], self.score['voices'], strict=True)):
            before, after = _outside(data, part, start, stop) if beats is not None else ([], [])
            middle = []
            for i, (item, event) in enumerate(zip(source['lines'][name], row, strict=True)):
                origin = dict(source='solve_canon', voice=voice, event=i, source_id=event['id'],
                              score_sha256=self.evidence['score_sha256'])
                middle.append(dict(item, id=f'canon:{revision}:{voice}:{i}', origin=[origin]))
            data['lines'][part] = before + middle + after
        link, = source['motives']
        return Plan.restore(data).develop(parts[0], (start + q(link['start']), start + q(link['end'])),
                                          target=parts[1], at=start + q(link['at']), transpose=link['transpose'])


def _outside(data, part, start, stop):
    old = data['edit']['score']['voices'][data['names'].index(part)]
    identities = {(a, b): event['id'] for a, b, event in c._time_voice(old)}
    before: list[dict] = []
    after: list[dict] = []
    for a, b, item in c._time_voice(data['lines'][part]):
        if b <= start or a >= stop:
            kept = item if item['id'] else dict(item, id=identities[a, b])
            (before if b <= start else after).append(kept)
    return before, after


class _Limit(Exception):
    pass


def _rhythms(spec, visit):
    first, second = spec.counts
    shared = spec.imitate

    def choices(n, remaining, last):
        for d in (4, 2, 8):
            if (n == 1 or last == 0) and d != 8:
                continue
            if last and abs(d - last) > 4:
                continue
            if 2 * (n - 1) <= remaining - d <= 8 * (n - 1):
                yield d

    @cache
    def possible(n, remaining, last):
        if n == 0:
            return remaining == 0 and last == 8
        return any(possible(n - 1, remaining - d, d) for d in choices(n, remaining, last))

    def extend(row, end, count):
        n = count - len(row)
        if not n:
            if end == 0:
                yield row
            return
        for d in choices(n, end, row[-1]):
            if possible(n - 1, end - d, d):
                visit()
                yield from extend((*row, d), end - d, count)

    def prefix(row, left, right):
        i = len(row)
        if i == shared:
            for a in extend(row, left, first):
                for b in extend(row, right, second):
                    yield a, b
            return
        for d in choices(first - i, left, row[-1] if row else 0):
            if possible(first - i - 1, left - d, d) and possible(second - i - 1, right - d, d):
                visit()
                yield from prefix((*row, d), left - d, right - d)

    target = 2 * (first + second) + spec.delay // 2
    for end in sorted(range(8, first * 8 + 1, 8), key=lambda t: abs(t - target)):
        if possible(first, end, 0) and possible(second, end - spec.delay, 0):
            yield from prefix((), end, end - spec.delay)


_CONSONANT = {0, 3, 4, 7, 8, 9, 12, 15, 16}
_PERFECT = {0, 7, 12}


def _domains(spec):
    def scale(low, high):
        return tuple(sorted((k for k in range(low, high + 1) if k % 12 in {0, 2, 4, 5, 7, 9, 11}),
                            key=lambda k: abs(k * 2 - low - high)))

    a, b = [scale(*bounds) for bounds in spec.ranges]
    finals = [(x, y) for x in a for y in b if min(x, y) % 12 == 0 and abs(x - y) in _PERFECT]
    domains = [[a] * spec.counts[0], [b] * spec.counts[1]]
    for v in (0, 1):
        domains[v][-1] = tuple(k for k in domains[v][-1] if any(pair[v] == k for pair in finals))
    for i in range(spec.imitate):
        domains[0][i] = tuple(k for k in domains[0][i] if k + spec.transpose in domains[1][i])
    domains[0][0] = tuple(k for k in domains[0][0] if k % 12 in {0, 4, 7})
    return domains


def _pitches(spec, rhythm, domains, visit):
    times = [tuple(accumulate(row, initial=delay)) for row, delay in zip(rhythm, (0, spec.delay), strict=True)]
    order = sorted((t, v, i) for v, line in enumerate(times) for i, t in enumerate(line[:-1]))
    notes: list[list[int]] = [[], []]

    def search(index, pending):
        if index == len(order):
            return tuple(map(tuple, notes))
        t, v, i = order[index]
        line, other = notes[v], notes[1 - v]
        j = len(other) - 1
        overlap = j >= 0 and t < times[1 - v][j + 1]
        last = i + 1 == spec.counts[v]
        pitches = domains[v][i]
        if v == 1 and i < spec.imitate:
            pitches = (other[i] + spec.transpose,)
        for k in pitches:
            visit()
            if i and not 1 <= abs(k - line[-1]) <= 3:
                continue
            if pending[v] and (k - line[-1]) * pending[v] not in (1, 2):
                continue
            if k >= spec.ranges[v][1] and (not i or k in line):
                continue
            if last:
                peak = max(line)
                if k >= peak or line[0] == peak or line.count(peak) != 1:
                    continue
                if v and (min(k, other[-1]) % 12 or abs(k - other[-1]) not in _PERFECT
                          or (k - line[-1]) * (other[-1] - other[-2]) >= 0):
                    continue
            direction = 0
            if overlap:
                distance = abs(other[-1] - k)
                together = t == times[1 - v][j]
                if (together and i and j and distance in _PERFECT
                        and abs(other[-2] - line[-1]) == distance):
                    continue
                if distance not in _CONSONANT:
                    if (together or not i or not j or last or j + 1 == spec.counts[1 - v]
                            or abs(line[-1] - other[-1]) not in _CONSONANT or abs(k - line[-1]) > 2):
                        continue
                    direction = 1 if k > line[-1] else -1
            line.append(k)
            following = pending.copy()
            following[v] = direction
            answer = search(index + 1, following)
            if answer:
                return answer
            line.pop()
        return None

    return search(0, [0, 0])


def _render(spec, rhythm, pitches):
    voices = ('lead', 'answer')
    plan = Plan(key='C major', meter=(2, 4), sections=[('canon', sum(rhythm[0]) // 8)],
                parts=dict(zip(voices, spec.ranges, strict=True)))
    for name, row, keys, delay in zip(voices, rhythm, pitches, (0, spec.delay), strict=True):
        events: list[Note | Rest] = [Rest(Fraction(delay, 4))] if delay else []
        events.extend(Note(k, Fraction(d, 4)) for k, d in zip(keys, row, strict=True))
        plan = plan.line(name, events)
    span = Fraction(sum(rhythm[0][:spec.imitate]), 4)
    plan = plan.develop('lead', (0, span), target='answer', at=Fraction(spec.delay, 4), transpose=spec.transpose)
    result = realize(plan, seed=0, order='left_to_right', max_solutions=1)
    if not result.feasible:
        raise RuntimeError('Composer realization failed: ' + result.record['stop'])
    score = result.candidates[0].score
    evidence = verify_plan(plan, score, result.candidates[0].harmony)
    if evidence['status'] != 'passed':
        raise RuntimeError('Composer rejected the canon')
    return score, evidence, plan


def solve(spec: Canon, *, max_nodes: int = 1000000) -> CanonResult:
    """Find one florid canon. Nodes count attempted pitch and viable duration assignments."""
    if type(max_nodes) != int or max_nodes <= 0:
        raise ValueError('positive integer node budget required')
    nodes = rhythms = 0

    def visit():
        nonlocal nodes
        if nodes >= max_nodes:
            raise _Limit
        nodes += 1

    domains = _domains(spec)
    if any(not domain for row in domains for domain in row):
        return CanonResult('infeasible', nodes, rhythms, None, None)
    try:
        for rhythm in _rhythms(spec, visit):
            rhythms += 1
            pitches = _pitches(spec, rhythm, domains, visit)
            if pitches:
                score, evidence, plan = _render(spec, rhythm, pitches)
                return CanonResult('solved', nodes, rhythms, score, evidence, plan)
    except _Limit:
        return CanonResult('node_limit', nodes, rhythms, None, None)
    return CanonResult('infeasible', nodes, rhythms, None, None)
