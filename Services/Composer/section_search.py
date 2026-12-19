from collections.abc import Callable, Mapping
from copy import deepcopy
from dataclasses import asdict, dataclass

from .composer import _time_voice, digest
from .generator import Realization, solve
from .generator_check import verify_plan
from .generator_harmony import track
from .generator_plan import Plan, pair, q, section_bars
from .generator_structure import section_events, section_span


@dataclass(frozen=True)
class SectionState:
    section: str
    incoming: dict
    previous_key: str | None
    previous_chord: str | None
    key: str
    themes: list[dict]
    remaining: list[dict]


@dataclass
class SectionResult:
    score: dict | None
    harmony: list | None
    evidence: dict | None
    record: dict


@dataclass
class _Decision:
    plan: Plan
    voices: list
    harmony: list
    checkpoint: dict | None
    fingerprint: str


def _partition(data, sections):
    slots = track(data)
    cursor = index = 0
    spans = {}
    for name in sections:
        a, b = section_span(data, name)
        if not isinstance(name, str) or a != cursor:
            raise ValueError('sections must partition the form in order')
        start = index
        while index < len(slots) and q(slots[index]['end']) <= b:
            index += 1
        if start == index or q(slots[index - 1]['end']) != b:
            raise ValueError('split harmony at section boundaries')
        spans[name] = slots[start:index]
        cursor = b
    if index != len(slots):
        raise ValueError('sections must cover the form')
    return spans


def _state(data, name, slots, prefix, voices):
    start, _ = section_span(data, name)
    lines = {part: _time_voice(voice) for part, voice in zip(data['names'], voices, strict=True)}
    themes = []
    for link in data['shares']:
        if section_span(data, link['source'])[1] <= start < section_span(data, link['target'])[1]:
            events = section_events(data, lines[link['part']], link['source'])
            themes.append(dict(link=link, events=[dict(e, duration=pair(b-a)) for a, b, e in events]))
    remaining = []
    for goal in data.get('densities', []):
        a, b = section_span(data, goal['section'])
        if a <= start < b:
            count = sum(t >= a and event['pitch'] is not None for t, _, event in lines[goal['part']])
            remaining.append(dict(goal, minimum=max(0, goal['minimum'] - count), maximum=goal['maximum'] - count))
    incoming = {part: line[-1][2] for part, line in lines.items() if line}
    previous = prefix[-1] if prefix else None
    return SectionState(name, incoming, track(previous.plan.data)[-1]['key'] if previous else None,
                        previous.harmony[-1] if previous else None, slots[0]['key'], themes, remaining)


def _local_plan(data, state, slots, source):
    plan = source if isinstance(source, Plan) else source(deepcopy(state))
    if not isinstance(plan, Plan) or plan.data['names'] != data['names']:
        raise ValueError('expected a section Plan with matching parts')
    start, stop = section_span(data, state.section)
    actual = [(q(s['start']) + start, q(s['end']) + start, s['key']) for s in track(plan.data)]
    expected = [(q(s['start']), q(s['end']), s['key']) for s in slots]
    if actual != expected:
        raise ValueError('section harmony grid or key mismatch')
    for goal in state.remaining:
        end = section_span(data, goal['section'])[1]
        if stop <= end:
            plan = plan.density(goal['part'], None, minimum=goal['minimum'] if stop == end else 0,
                                maximum=goal['maximum'])
    return plan


def _voices(candidate: Realization, offset):
    voices = deepcopy(candidate.score['voices'])
    for voice in voices:
        for event in voice:
            if not candidate.mapping['p:' + event['id']]['item']['id']:
                stem, bar, index = event['id'].rsplit(':', 2)
                event['id'] = f'{stem}:{offset + int(bar)}:{index}'
    return voices


def _join(prefix, names):
    return [[event for decision in prefix for event in decision.voices[i]] for i in range(len(names))]


def solve_sections(whole: Plan, sections: Mapping[str, Plan | Callable[[SectionState], Plan]], *,
                   max_backtracks: int, max_nodes: int = 50000, seed: int = 0) -> SectionResult:
    if any(type(n) is not int or n < 0 for n in (max_backtracks, max_nodes)):
        raise ValueError('expected nonnegative section budgets')
    data = whole.data
    sources = dict(sections)
    slots = _partition(data, sources)
    names = list(sources)
    record: dict = dict(max_nodes=max_nodes, max_backtracks=max_backtracks, seed=seed, nodes=0, backtracks=0,
                  spans={name: [pair(t) for t in section_span(data, name)] for name in names}, attempts=[])

    def finish(stop, score=None, harmony=None, evidence=None):
        status = 'feasible' if score else 'infeasible_in_domain' if stop == 'exhausted' else 'budget_exhausted'
        record.update(stop=stop, status=status)
        return SectionResult(score, harmony, evidence, record)

    prefix: list[_Decision] = []
    retry: _Decision | None = None
    reopened: list[str] = []
    while True:
        if record['nodes'] >= max_nodes:
            return finish('max_nodes')
        name = names[len(prefix)]
        state = _state(data, name, slots[name], prefix, _join(prefix, data['names']))
        plan = retry.plan if retry else _local_plan(data, state, slots[name], sources[name])
        checkpoint: dict | None = retry.checkpoint if retry else None
        # Resumed searches count both nodes and solutions from the first visit.
        spent = checkpoint['record']['nodes'] if checkpoint else 0
        seen = len(checkpoint['candidates']) if checkpoint else 0
        result = solve(plan, seed=seed, max_nodes=spent + max_nodes - record['nodes'],
                       max_solutions=seen + 1, save_state=True, resume=checkpoint)
        delta = result.record['nodes'] - spent
        record['nodes'] += delta
        attempt = dict(section=name, state=asdict(state), nodes=delta, stop=result.record['stop'],
                       frozen={n: d.fingerprint for n, d in zip(names, prefix)}, reopened=reopened,
                       open=names[len(prefix):], candidate=None)
        record['attempts'].append(attempt)
        retry, reopened = None, []
        if len(result.candidates) > seen:
            candidate = result.candidates[-1]
            voices = _voices(candidate, section_bars(data, name).start)
            fingerprint = digest([voices, candidate.harmony])
            attempt['candidate'] = fingerprint
            prefix.append(_Decision(plan, voices, candidate.harmony, result.checkpoint, fingerprint))
            if len(prefix) < len(names):
                continue
            score = dict(version=1, voices=_join(prefix, data['names']))
            harmony = [chord for decision in prefix for chord in decision.harmony]
            report = verify_plan(whole, score, harmony)
            if report['status'] == 'passed':
                return finish('verified', score, harmony, report)
            attempt['violations'] = report['violations']
        elif result.record['stop'] != 'exhausted':
            return finish(result.record['stop'])
        else:
            conflicts = {row['rule'] for row in result.record['deletions']}
            conflicts.update(issue['kind'] for row in result.record['complete']
                             for issue in row['violations'] if 'kind' in issue)
            attempt['conflicts'] = sorted(conflicts)

        index = next((i for i in reversed(range(len(prefix))) if prefix[i].checkpoint), None)
        if index is None:
            return finish('exhausted')
        if record['nodes'] >= max_nodes:
            return finish('max_nodes')
        if record['backtracks'] >= max_backtracks:
            return finish('max_backtracks')
        record['backtracks'] += 1
        retry = prefix[index]
        reopened = names[index:len(prefix)]
        del prefix[index:]
