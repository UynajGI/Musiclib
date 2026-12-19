import argparse
from collections import Counter
from fractions import Fraction
from importlib.metadata import version
import json
from pathlib import Path
import platform
import random
import statistics
from time import perf_counter_ns

if __package__:
    from .composer_peers import KEYS, ROMAN, digest
else:
    from composer_peers import KEYS, ROMAN, digest


PARTS = ('s', 'a', 't', 'b')
RANGES = ((72, 83), (55, 75), (47, 67), (36, 47))
SCALE = (0, 2, 4, 5, 7, 9, 11)
CONFIG = {
    'musiclib': dict(order='left_to_right', max_solutions=1, max_nodes=50000),
    'musiclib-dp': dict(algorithm='dynamic_programming', fixed_outer=['s', 'b']),
    'musiclib-complete': dict(algorithm='dynamic_programming', fixed_outer=['s', 'b'], require_complete=True),
    'musiclib-weighted': dict(algorithm='dynamic_programming', fixed_outer=['s', 'b'], omission_cost=2),
    'musiclang': dict(method='voices', max_iter=100, max_norm=3, change_octave_fixed=False,
                      fixed_voices=['piano__0', 'piano__3']),
}
OBJECTIVES = {
    'musiclib': 'first_feasible',
    'musiclib-dp': 'minimum_sum_absolute_inner_semitone_motion',
    'musiclib-complete': 'minimum_inner_motion_with_complete_chords',
    'musiclib-weighted': 'minimum_inner_motion_plus_omitted_tone_penalties',
    'musiclang': 'musiclang_voice_leading_mean_all_voice_motion_with_soft_crossing',
}


BUDGET_PAIRS = {'musiclang-motion': 'musiclib-dp', 'musiclang-weighted': 'musiclib-weighted',
                'musiclang-complete': 'musiclib-complete'}
CANDIDATE_LIMIT = 101
for reference, solver in BUDGET_PAIRS.items():
    # Six triad steps cover two octaves from any initial chord tone.
    CONFIG[reference] = dict(CONFIG['musiclang'], max_iter=CANDIDATE_LIMIT - 1, max_norm=6,
                             evaluation='resolved_voicing', require_complete=CONFIG[solver].get('require_complete', False),
                             omission_cost=CONFIG[solver].get('omission_cost', 0))
    OBJECTIVES[reference] = OBJECTIVES[solver]


def inputs(seed):
    rng = random.Random(seed)
    tonic = seed % 12
    degrees = [0, rng.choice([2, 3, 5]), rng.choice([1, 3]), 0,
               rng.choice([2, 5]), rng.choice([1, 3]), 4, 0]
    slots = []
    for d in degrees:
        pcs = [(tonic + SCALE[(d + i) % 7]) % 12 for i in (0, 2, 4)]
        melody = rng.choice([0, 2] if d == 4 else [0, 1, 2])
        slots.append(dict(chord=ROMAN[d], pcs=pcs, soprano=72 + pcs[melody], bass=36 + pcs[0],
                          initial_inner=[60 + pcs[1], 48 + pcs[2]]))
    return dict(seed=seed, key=KEYS[tonic] + ' major', slots=slots)


def _lines(pitches):
    return [[[str(i), str(i + 1), pitch] for i, pitch in enumerate(line)] for line in pitches]


def _pitches(output):
    return [[event[2] for event in line] for line in output]


def _resolved(case, output, config):
    check = evaluate(case, output)
    failures = list(check['violations'])
    if 'inner_cost' not in check:
        return dict(passed=False, violations=failures, cost=None)
    omitted = sum(len(set(slot['pcs']) - {event[2] % 12 for event in events})
                  for slot, events in zip(case['slots'], zip(*output, strict=True), strict=True))
    if check['unresolved']:
        failures.append('resolution')
    if config.get('require_complete') and omitted:
        failures.append('incomplete')
    cost = check['inner_cost'] + config.get('omission_cost', 0) * omitted
    return dict(passed=not failures, violations=failures, cost=None if failures else cost,
                inner_motion=check['inner_cost'], omitted_tones=omitted, complete_triads=check['complete_triads'])


def _rank(check):
    if check['passed']:
        return (0, check['cost'])
    return (len(check['violations']), check['omitted_tones'] if 'incomplete' in check['violations'] else 0,
            check['inner_motion'])


def musiclang_renderer(engine='musiclang'):
    from musiclang import Score, Tonality
    from musiclang.library import I, II, III, IV, V, VI, b0, b1, b2
    from musiclang.transform import VoiceLeading

    class ResolvedVoiceLeading(VoiceLeading):
        def eval_solution(self, dvals):
            matrix = (self.get_pitch_solution(dvals) + 60).tolist()
            pitches = [matrix[self.instruments.index(f'piano__{i}')] for i in range(4)]
            self.trace.append(pitches)
            return _rank(_resolved(self.case, _lines(pitches), CONFIG[engine]))

    def render(case):
        key = Tonality(KEYS.index(case['key'].split()[0]), 'M')
        chords = []
        for slot in case['slots']:
            chord = (I, II, III, IV, V, VI)[ROMAN.index(slot['chord'])] % key
            voices = {}
            pitches = [slot['soprano'], *slot['initial_inner'], slot['bass']]
            for i, pitch in enumerate(pitches):
                note = (b0, b1, b2)[slot['pcs'].index(pitch % 12)]
                shift, residue = divmod(pitch - 60 - chord.to_pitch(note), 12)
                if residue:
                    raise ValueError('different chord pitch classes')
                voices[f'piano__{i}'] = note.o(shift)
            chords.append(chord(**voices))
        if engine == 'musiclang':
            optimizer = VoiceLeading(seed=case['seed'], **CONFIG['musiclang'])
        else:
            options = {key: CONFIG[engine][key] for key in CONFIG['musiclang']}
            optimizer = ResolvedVoiceLeading(seed=case['seed'], **options)
            optimizer.case, optimizer.trace = case, []
        result = optimizer.optimize(Score(chords))
        lines = {f'piano__{i}': [] for i in range(4)}
        for event in result.to_sequence().itertuples():
            pitch = None if event.silence else 60 + int(event.pitch)
            lines[event.instrument].append([str(event.start), str(event.end), pitch])
        output = list(lines.values())
        if engine == 'musiclang':
            return output, dict(stop='max_iter')
        # VoiceLeading 0.26.0 rechecks the incumbent after the last proposal.
        if len(optimizer.trace) != CANDIDATE_LIMIT + 1 or optimizer.trace.pop() != _pitches(output):
            raise ValueError('unexpected MusicLang evaluation trace')
        return output, dict(stop='max_iter', candidates=optimizer.trace)
    return render


def musiclib_renderer(engine='musiclib'):
    from Services.Composer import Note, Plan, melodic_motion, music_rule, optimize_voicing, solve

    def render(case):
        slots = case['slots']
        rules = [music_rule(high + low, 'vertical', high, low, allowed=range(1, 49))
                 for high, low in zip(PARTS, PARTS[1:])] if engine == 'musiclib' else []
        plan = Plan(key=case['key'], meter=(4, 4), sections=[('A', 2)],
                    parts=dict(zip(PARTS, RANGES)), rules=rules)
        plan = plan.progression([(1, slot['chord']) for slot in slots], functional=False)
        for part, field in [('s', 'soprano'), ('b', 'bass')]:
            plan = plan.line(part, [Note(slot[field], 1) for slot in slots])
        if CONFIG[engine].get('algorithm') == 'dynamic_programming':
            result = optimize_voicing(plan, fixed_outer=tuple(CONFIG[engine]['fixed_outer']),
                                      require_complete=CONFIG[engine].get('require_complete', False),
                                      omission_cost=CONFIG[engine].get('omission_cost', 0))
            search = dict(result.metrics, stop=result.metrics['status'], cost=result.cost)
            score = result.score
        else:
            for part in ('a', 't'):
                plan = plan.rhythm(part, [[1] * 4]).prefer(melodic_motion(part), weight=1)
            result = solve(plan, seed=case['seed'], **CONFIG[engine])
            search = dict(stop=result.record['stop'], nodes=result.record['nodes'], status=result.record['status'])
            score = result.best_explored[0].score if result.feasible else None
        if score is None:
            return None, search
        lines = []
        for voice in score['voices']:
            line, start = [], Fraction(0)
            for event in voice:
                end = start + Fraction(*event['duration'])
                p = event['pitch']
                pitch = None if p is None else 12 * (p['octave'] + 1) + SCALE['CDEFGAB'.index(p['letter'])] + p['alter']
                line.append([str(start), str(end), pitch])
                start = end
            lines.append(line)
        return lines, search
    return render


def evaluate(case, output):
    slots = case['slots']
    if output is None:
        return dict(passed=False, violations=['no_score'])
    if len(output) != 4 or any(len(line) != len(slots) for line in output):
        return dict(passed=False, violations=['coverage'])
    violations = set()
    complete, unresolved = 0, 0
    motion = [0] * 4
    previous = None
    for i, slot in enumerate(slots):
        pitches = []
        for line, (low, high) in zip(output, RANGES, strict=True):
            start, end, pitch = line[i]
            if (start, end) != (str(i), str(i + 1)):
                violations.add('timing')
            if type(pitch) is not int:
                return dict(passed=False, violations=['pitch'])
            if not low <= pitch <= high:
                violations.add('range')
            pitches.append(pitch)
        if pitches[0] != slot['soprano']:
            violations.add('melody')
        if pitches[-1] != slot['bass'] or min(pitches) != slot['bass']:
            violations.add('bass')
        gaps = [a - b for a, b in zip(pitches, pitches[1:])]
        if any(gap == 0 for gap in gaps):
            violations.add('unison')
        if any(gap < 0 for gap in gaps):
            violations.add('crossing')
        pcs = {p % 12 for p in pitches}
        if not pcs.issubset(slot['pcs']):
            violations.add('chord')
        complete += pcs == set(slot['pcs'])
        if previous:
            prev = slots[i - 1]
            for v, (a, b) in enumerate(zip(previous, pitches, strict=True)):
                motion[v] += abs(a - b)
                if prev['chord'] == 'V' and a % 12 == prev['pcs'][1] and b != a + 1:
                    unresolved += 1
        previous = pitches
    return dict(passed=not violations, violations=sorted(violations), complete_triads=complete,
                unresolved=unresolved, motion=motion, inner_cost=sum(motion[1:3]), total_cost=sum(motion))


def _check(engine, case, output):
    check = evaluate(case, output)
    if engine in BUDGET_PAIRS:
        check.update(_resolved(case, output, CONFIG[engine]))
    return check


def metadata(engine, start, count):
    return dict(task='voicing', engine=engine, objective=OBJECTIVES[engine], config=CONFIG[engine],
                start=start, count=count, parts=list(PARTS), ranges=list(map(list, RANGES)),
                unit='quarter', cost_unit='semitone')


def run(engine, start, count):
    import resource
    if engine == 'musiclang' or engine in BUDGET_PAIRS:
        release = version('musiclang')
        if release != '0.26.0':
            raise ValueError('expected MusicLang 0.26.0')
        render = musiclang_renderer(engine)
    else:
        import tomllib
        project = Path(__file__).resolve().parents[1] / 'pyproject.toml'
        release = tomllib.loads(project.read_text(encoding='utf-8'))['project']['version']
        render = musiclib_renderer(engine)
    rows = []
    for seed in range(start, start + count):
        case = inputs(seed)
        begin = perf_counter_ns()
        try:
            output, search = render(case)
        except Exception as exc:
            output, search = None, dict(stop='error', error=repr(exc))
        elapsed = perf_counter_ns() - begin
        rows.append(dict(case=case, output=output, search=search, elapsed_ns=elapsed, check=_check(engine, case, output)))
    return dict(**metadata(engine, start, count), version=release, python=platform.python_version(),
                peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, rows=rows)


def summarize(report):
    rows = report['rows']
    ns = sorted(row['elapsed_ns'] for row in rows)
    passed = [row['check'] for row in rows if row['check']['passed']]
    return dict(engine=report['engine'], objective=report['objective'], count=len(rows), passed=len(passed),
                violations=Counter(v for row in rows for v in row['check']['violations']),
                stops=Counter(row['search']['stop'] for row in rows),
                complete_triads=sum(c['complete_triads'] for c in passed),
                complete_scores=sum(c['complete_triads'] == 8 for c in passed),
                unresolved_scores=sum(c['unresolved'] > 0 for c in passed),
                median_ns=statistics.median(ns), p95_ns=ns[(95 * len(ns) + 99) // 100 - 1], peak_rss=report['peak_rss'])


def paired_mean(deltas):
    if not deltas:
        return None
    rng = random.Random(0)
    means = sorted(statistics.fmean(rng.choices(deltas, k=len(deltas))) for _ in range(2000))
    return dict(mean=statistics.fmean(deltas), bootstrap95=[means[49], means[1949]])


def resolved_comparison(reports, budget_ms):
    if type(budget_ms) is not int or budget_ms <= 0:
        raise ValueError('positive per-case budget in milliseconds required')
    if [r['engine'] for r in reports] != ['musiclib-dp', 'musiclang']:
        raise ValueError('resolved comparison requires musiclib-dp and musiclang')
    rows = []
    for left, right in zip(*(r['rows'] for r in reports), strict=True):
        pair = dict(seed=left['case']['seed'])
        for engine, row in zip(('musiclib-dp', 'musiclang'), (left, right), strict=True):
            check = row['check']
            failures = list(check['violations'])
            if check.get('unresolved'):
                failures.append('resolution')
            if row['elapsed_ns'] > budget_ms * 1_000_000:
                failures.append('deadline')
            pair[engine] = dict(passed=not failures, violations=failures,
                                cost=None if failures else check['inner_cost'])
        rows.append(pair)
    summary = {}
    for engine in ('musiclib-dp', 'musiclang'):
        summary[engine] = dict(passed=sum(row[engine]['passed'] for row in rows),
                               violations=Counter(v for row in rows for v in row[engine]['violations']))
    deltas = [row['musiclib-dp']['cost'] - row['musiclang']['cost'] for row in rows
              if row['musiclib-dp']['passed'] and row['musiclang']['passed']]
    return dict(budget_ms=budget_ms, objective='minimum_sum_absolute_inner_semitone_motion',
                require_complete=False, count=len(rows), both=len(deltas), summary=summary,
                inner_cost=paired_mean(deltas), higher=sum(d > 0 for d in deltas), pairs=rows)


def _budget_row(engine, row):
    case, output, search = row['case'], row['output'], row['search']
    config = CONFIG[engine]
    final = _resolved(case, output, config)
    if output is None:
        if search['stop'] not in ('error', 'infeasible'):
            raise ValueError('missing final output')
        return dict(candidates=0, first=None, first_feasible=None, best=None, final=final)
    if engine not in BUDGET_PAIRS:
        if not final['passed'] or search.get('cost') != final['cost']:
            raise ValueError('invalid dynamic programming result')
        first = dict(index=1, **final)
        return dict(candidates=1, first=first, first_feasible=first, best=first, final=final,
                    transition_checks=search['transition_checks'])
    trace = search['candidates']
    slots = case['slots']
    initial = [[slot['soprano'], *slot['initial_inner'], slot['bass']] for slot in slots]
    if (search['stop'] != 'max_iter' or len(trace) != CANDIDATE_LIMIT
            or trace[0] != list(map(list, zip(*initial, strict=True)))):
        raise ValueError('invalid initial voicing or candidate budget')
    checks = []
    for i, pitches in enumerate(trace, 1):
        check = _resolved(case, _lines(pitches), config)
        if ('inner_motion' not in check or pitches[0] != trace[0][0] or pitches[-1] != trace[0][-1]
                or 'chord' in check['violations']):
            raise ValueError('invalid pitch trace or changed fixed voice')
        checks.append(dict(index=i, **check))
    winner = min(checks, key=_rank)
    if output != _lines(trace[winner['index'] - 1]):
        raise ValueError('final voicing differs from incumbent')
    return dict(candidates=len(checks), first=checks[0], first_feasible=next((c for c in checks if c['passed']), None),
                best=winner if winner['passed'] else None, final=final)


def _budget_comparison(reports):
    left, right = engines = [r['engine'] for r in reports]
    pairs = []
    for rows in zip(*(r['rows'] for r in reports), strict=True):
        pair = {engine: _budget_row(engine, row) for engine, row in zip(engines, rows, strict=True)}
        pairs.append(dict(seed=rows[0]['case']['seed'], delta_ns=rows[0]['elapsed_ns'] - rows[1]['elapsed_ns'], **pair))
    paired = dict(direction=f'{left} - {right}', objective=OBJECTIVES[left], candidate_limit=CANDIDATE_LIMIT,
                  candidate_unit='complete_voicing_including_initial_and_repeated_proposals',
                  writable=['a.pitch', 't.pitch'], require_complete=CONFIG[left].get('require_complete', False),
                  omission_cost=CONFIG[left].get('omission_cost', 0), require_resolution=True)
    for phase in ('first', 'first_feasible', 'best', 'final'):
        costs = {e: [(p[e][phase] or {}).get('cost') for p in pairs] for e in engines}
        joined = list(zip(costs[left], costs[right], strict=True))
        both = [(a, b) for a, b in joined if a is not None and b is not None]
        deltas = [a - b for a, b in both]
        paired[phase] = dict(passed={e: sum(c is not None for c in costs[e]) for e in engines}, both=len(both),
                             feasibility=paired_mean([(a is not None) - (b is not None) for a, b in joined]),
                             mean_cost=[statistics.fmean(c) for c in zip(*both, strict=True)],
                             cost=paired_mean(deltas), higher=sum(d > 0 for d in deltas), equal=deltas.count(0))
    return dict(task='voicing', hashes=list(map(digest, reports)), summary=list(map(summarize, reports)),
                paired=paired, pairs=pairs)


def compare(reports, start, count, *, budget_ms=None):
    engines = tuple(report.get('engine') for report in reports)
    order = ('musiclib-weighted', 'musiclib-complete', 'musiclib-dp', 'musiclib', 'musiclang')
    matched = len(engines) == 2 and engines[1] in BUDGET_PAIRS
    if matched:
        if engines[0] != BUDGET_PAIRS[engines[1]] or budget_ms is not None:
            raise ValueError('expected matching objectives and candidate budget only')
        if not reports[0].get('python') or reports[0]['python'] != reports[1].get('python'):
            raise ValueError('mismatched Python versions')
    elif len(engines) != 2 or any(e not in order for e in engines) or order.index(engines[0]) >= order.index(engines[1]):
        raise ValueError('expected two distinct engines in this order: ' + ', '.join(order))
    for engine, report in zip(engines, reports, strict=True):
        if any(report.get(key) != value for key, value in metadata(engine, start, count).items()):
            raise ValueError('mismatched peer run')
        if (engine == 'musiclang' or engine in BUDGET_PAIRS) and report.get('version') != '0.26.0':
            raise ValueError('wrong MusicLang release')
        for seed, row in zip(range(start, start + count), report['rows'], strict=True):
            case = inputs(seed)
            check = _check(engine, case, row['output'])
            if check['passed'] and CONFIG[engine].get('algorithm') == 'dynamic_programming':
                resolved = _resolved(case, row['output'], CONFIG[engine])
                if (row['search']['stop'] != 'optimal' or row['search'].get('cost') != resolved['cost']
                        or not resolved['passed']):
                    raise ValueError(f'invalid optimized voicing at {seed}')
            if (digest(case) != digest(row['case']) or digest(row['check']) != digest(check)
                    or type(row['elapsed_ns']) is not int or row['elapsed_ns'] < 0):
                raise ValueError(f'invalid peer witness at {seed}')
    if matched:
        return _budget_comparison(reports)
    left_name, right_name = engines
    pairs = []
    for left, right in zip(*(report['rows'] for report in reports), strict=True):
        a, b = left['check'], right['check']
        both = a['passed'] and b['passed']
        pairs.append(dict(seed=left['case']['seed'], **{left_name: a, right_name: b}, both=both,
                          delta_inner=a['inner_cost'] - b['inner_cost'] if both else None,
                          delta_ns=left['elapsed_ns'] - right['elapsed_ns']))
    both = [p for p in pairs if p['both']]
    deltas = [p['delta_inner'] for p in both]
    paired = dict(both=len(both), direction=f'{left_name} - {right_name}',
                  objectives={e: OBJECTIVES[e] for e in engines},
                  feasibility=paired_mean([p[left_name]['passed'] - p[right_name]['passed'] for p in pairs]),
                  inner_cost=paired_mean(deltas), lower=sum(d < 0 for d in deltas), equal=deltas.count(0),
                  higher=sum(d > 0 for d in deltas),
                  mean_inner={e: statistics.fmean(p[e]['inner_cost'] for p in both) if both else None for e in engines})
    result = dict(task='voicing', hashes=list(map(digest, reports)), summary=list(map(summarize, reports)),
                  paired=paired, pairs=pairs)
    if budget_ms is not None:
        result['resolved'] = resolved_comparison(reports, budget_ms)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('engine', choices=(*CONFIG, 'compare'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reports', type=Path, nargs=2, metavar=('LEFT', 'RIGHT'))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=240)
    parser.add_argument('--budget-ms', type=int, help='score resolved outputs delivered within this per-case deadline')
    args = parser.parse_args()
    if args.budget_ms is not None and (args.engine != 'compare' or args.budget_ms <= 0):
        parser.error('positive --budget-ms is for comparison only')
    if args.count < 1 or args.start < 0 or args.start + args.count > 2**32 or (args.engine == 'compare') != bool(args.reports):
        parser.error('expected uint32 seeds, positive count and two reports for comparison only')
    if args.engine == 'compare':
        result = compare([json.loads(p.read_bytes()) for p in args.reports], args.start, args.count,
                         budget_ms=args.budget_ms)
        summary = result['summary']
        print(json.dumps(result['paired']))
    else:
        result = run(args.engine, args.start, args.count)
        summary = [summarize(result)]
    with args.output.open('x', encoding='utf-8') as stream:
        json.dump(result, stream, separators=(',', ':'))
    print(json.dumps(summary))
    return int(any(s['stops'].get('error') for s in summary))


if __name__ == '__main__':
    raise SystemExit(main())
