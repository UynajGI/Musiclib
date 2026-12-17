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

from composer_peers import KEYS, ROMAN, digest


PARTS = ('s', 'a', 't', 'b')
RANGES = ((72, 83), (55, 75), (47, 67), (36, 47))
SCALE = (0, 2, 4, 5, 7, 9, 11)
CONFIG = {
    'musiclib': dict(order='left_to_right', max_solutions=1, max_nodes=50000),
    'musiclang': dict(method='voices', max_iter=100, max_norm=3, change_octave_fixed=False,
                      fixed_voices=['piano__0', 'piano__3']),
}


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


def musiclang_renderer():
    from musiclang import Score, Tonality
    from musiclang.library import I, II, III, IV, V, VI, b0, b1, b2
    from musiclang.transform import VoiceLeading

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
        optimizer = VoiceLeading(seed=case['seed'], **CONFIG['musiclang'])
        result = optimizer.optimize(Score(chords))
        lines = {f'piano__{i}': [] for i in range(4)}
        for event in result.to_sequence().itertuples():
            pitch = None if event.silence else 60 + int(event.pitch)
            lines[event.instrument].append([str(event.start), str(event.end), pitch])
        return list(lines.values()), dict(stop='max_iter')
    return render


def musiclib_renderer():
    from Services.Composer import Note, Plan, melodic_motion, music_rule, solve

    def render(case):
        slots = case['slots']
        rules = [music_rule(high + low, 'vertical', high, low, allowed=range(1, 49))
                 for high, low in zip(PARTS, PARTS[1:])]
        plan = Plan(key=case['key'], meter=(4, 4), sections=[('A', 2)],
                    parts=dict(zip(PARTS, RANGES)), rules=rules)
        plan = plan.progression([(1, slot['chord']) for slot in slots], functional=False)
        for part, field in [('s', 'soprano'), ('b', 'bass')]:
            plan = plan.line(part, [Note(slot[field], 1) for slot in slots])
        for part in ('a', 't'):
            plan = plan.rhythm(part, [[1] * 4]).prefer(melodic_motion(part), weight=1)
        result = solve(plan, seed=case['seed'], **CONFIG['musiclib'])
        search = dict(stop=result.record['stop'], nodes=result.record['nodes'], status=result.record['status'])
        if not result.feasible:
            return None, search
        chosen = result.best_explored[0]
        lines = []
        for voice in chosen.score['voices']:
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


def metadata(engine, start, count):
    return dict(task='voicing', engine=engine, config=CONFIG[engine], start=start, count=count,
                parts=list(PARTS), ranges=list(map(list, RANGES)), unit='quarter', cost_unit='semitone')


def run(engine, start, count):
    import resource
    if engine == 'musiclang':
        release = version(engine)
        if release != '0.26.0':
            raise ValueError('expected MusicLang 0.26.0')
        render = musiclang_renderer()
    else:
        import tomllib
        project = Path(__file__).resolve().parents[1] / 'pyproject.toml'
        release = tomllib.loads(project.read_text(encoding='utf-8'))['project']['version']
        render = musiclib_renderer()
    rows = []
    for seed in range(start, start + count):
        case = inputs(seed)
        begin = perf_counter_ns()
        try:
            output, search = render(case)
        except Exception as exc:
            output, search = None, dict(stop='error', error=repr(exc))
        elapsed = perf_counter_ns() - begin
        rows.append(dict(case=case, output=output, search=search, elapsed_ns=elapsed, check=evaluate(case, output)))
    return dict(**metadata(engine, start, count), version=release, python=platform.python_version(),
                peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, rows=rows)


def summarize(report):
    rows = report['rows']
    ns = sorted(row['elapsed_ns'] for row in rows)
    passed = [row['check'] for row in rows if row['check']['passed']]
    return dict(engine=report['engine'], count=len(rows), passed=len(passed),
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


def compare(reports, start, count):
    for engine, report in zip(CONFIG, reports, strict=True):
        if any(report[k] != value for k, value in metadata(engine, start, count).items()):
            raise ValueError('mismatched peer run')
        if engine == 'musiclang' and report['version'] != '0.26.0':
            raise ValueError('wrong MusicLang release')
        for seed, row in zip(range(start, start + count), report['rows'], strict=True):
            case = inputs(seed)
            if (digest(case) != digest(row['case']) or digest(row['check']) != digest(evaluate(case, row['output']))
                    or type(row['elapsed_ns']) is not int or row['elapsed_ns'] < 0):
                raise ValueError(f'invalid peer witness at {seed}')
    pairs = []
    for left, right in zip(*(report['rows'] for report in reports), strict=True):
        a, b = left['check'], right['check']
        both = a['passed'] and b['passed']
        pairs.append(dict(seed=left['case']['seed'], musiclib=a, musiclang=b, both=both,
                          delta_inner=a['inner_cost'] - b['inner_cost'] if both else None,
                          delta_ns=left['elapsed_ns'] - right['elapsed_ns']))
    both = [p for p in pairs if p['both']]
    deltas = [p['delta_inner'] for p in both]
    paired = dict(both=len(both), direction='musiclib - musiclang',
                  feasibility=paired_mean([p['musiclib']['passed'] - p['musiclang']['passed'] for p in pairs]),
                  inner_cost=paired_mean(deltas), lower=sum(d < 0 for d in deltas), equal=deltas.count(0),
                  higher=sum(d > 0 for d in deltas),
                  mean_inner={e: statistics.fmean(p[e]['inner_cost'] for p in both) if both else None for e in CONFIG})
    return dict(task='voicing', hashes=list(map(digest, reports)), summary=list(map(summarize, reports)),
                paired=paired, pairs=pairs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('engine', choices=(*CONFIG, 'compare'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reports', type=Path, nargs=2, metavar=('MUSICLIB', 'MUSICLANG'))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=240)
    args = parser.parse_args()
    if args.count < 1 or args.start < 0 or args.start + args.count > 2**32 or (args.engine == 'compare') != bool(args.reports):
        parser.error('expected uint32 seeds, positive count and two reports for comparison only')
    if args.engine == 'compare':
        result = compare([json.loads(p.read_bytes()) for p in args.reports], args.start, args.count)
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
