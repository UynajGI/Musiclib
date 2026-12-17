import argparse
from fractions import Fraction
from importlib.metadata import version
import json
from pathlib import Path
import platform
import random
from time import perf_counter_ns

from composer_peers import KEYS, ROMAN, digest, summarize


INSTRUMENTS = ['violin', 'viola', 'flute']
STEPS = (0, 2, 4, 5, 7, 9, 11, 12, 14, 16)
CONFIG = {
    'musiclib': dict(pattern='accompany', reassign='orchestrate', max_solutions=1, max_nodes=50000),
    'musiclang': dict(pattern='Patternator', reassign='replace_instruments', restart_each_chord=True),
}


def inputs(seed):
    rng = random.Random(seed)
    tonic = seed % 12
    first = seed // 12 % 4
    degrees = rng.sample(range(first, first + 3), 3)
    degrees.append(degrees[0])
    instruments = rng.sample(INSTRUMENTS, 3)
    shift = rng.choice([1, 2])
    patterns = []
    for count in rng.sample([4, 6, 8], 3):
        notes = [0, 1, 2, None] + rng.choices([0, 1, 2, None], k=count - 4)
        rng.shuffle(notes)
        patterns.append(notes)
    return dict(seed=seed, tonic=tonic, low=60 + (tonic + STEPS[first]) % 12, degrees=degrees,
                pattern=patterns, source=instruments, target=instruments[shift:] + instruments[:shift],
                voicing_order=rng.sample(range(3), 3))


def expected(case):
    lines = []
    for pattern in case['pattern']:
        width = Fraction(4, len(pattern))
        line = []
        for bar, degree in enumerate(case['degrees']):
            for i, rank in enumerate(pattern):
                start = 4 * bar + i * width
                pitch = None if rank is None else case['low'] + (
                    case['tonic'] + STEPS[degree + 2 * rank] - case['low']) % 12
                line.append([str(start), str(start + width), pitch])
        lines.append(line)
    return {stage: dict(zip(case[stage], lines, strict=True)) for stage in ('source', 'target')}


def musiclang_renderer():
    from musiclang import Score, Tonality
    from musiclang.library import I, II, III, IV, V, VI, NC, b0, b1, b2, r, x0, x1, x2
    from musiclang.transform.composing.patternator import Patternator

    def extract(score):
        lines = {}
        for event in score.to_sequence().itertuples():
            name = event.instrument.removesuffix('__0')
            pitch = None if event.silence else 60 + int(event.pitch)
            lines.setdefault(name, []).append([str(event.start), str(event.end), pitch])
        return lines

    def render(case):
        parts = [name + '__0' for name in case['source']]
        voices = {}
        for part, pattern in zip(parts, case['pattern'], strict=True):
            notes = [(r if rank is None else (x0, x1, x2)[rank]).set_duration(Fraction(4, len(pattern)))
                     for rank in pattern]
            line = notes[0]
            for note in notes[1:]:
                line += note
            voices[part] = line
        key = Tonality(case['tonic'], 'M')
        octave = -((case['tonic'] + STEPS[min(case['degrees'])]) // 12)
        voicing = {name: (b0, b1, b2)[rank].o(octave).set_duration(4)
                   for name, rank in zip(parts, case['voicing_order'], strict=True)}
        score = Score([((I, II, III, IV, V, VI)[i] % key)(**voicing) for i in case['degrees']])
        patternator = Patternator(restart_each_chord=CONFIG['musiclang']['restart_each_chord'])
        source = patternator(NC(**voices), score)
        mapping = {part: name + '__0' for part, name in zip(parts, case['target'], strict=True)}
        target = source.replace_instruments(**mapping)
        return dict(source=extract(source), target=extract(target))
    return render


def musiclib_renderer():
    from Services.Composer import Plan, harmony_at, solve, verify_plan

    def extract(score, evidence):
        if evidence['status'] != 'passed':
            raise ValueError('score rejected by Composer')
        lines = {}
        for instrument, voice in zip(evidence['instruments'], score['voices'], strict=True):
            line, start = [], Fraction(0)
            for event in voice:
                end = start + Fraction(*event['duration'])
                p = event['pitch']
                pitch = None if p is None else 12 * (p['octave'] + 1) + STEPS['CDEFGAB'.index(p['letter'])] + p['alter']
                line.append([str(start), str(end), pitch])
                start = end
            lines[instrument['name']] = line
        return lines

    def render(case):
        names = ('a', 'b', 'c')
        labels = [ROMAN[d] for d in case['degrees']]
        plan = Plan(key=KEYS[case['tonic']] + ' major', meter=(4, 4), sections=[('A', len(labels))],
                    parts={part: (case['low'], case['low'] + 11) for part in names})
        plan = plan.harmony(list(dict.fromkeys(labels))).require(harmony_at(list(range(len(labels)))) == labels)
        for name, pattern in zip(names, case['pattern'], strict=True):
            plan = plan.accompany(name, 'broken', pattern=[0 if x is None else x + 1 for x in pattern])
        source = plan.orchestrate(dict(zip(names, case['source'], strict=True)))
        config = CONFIG['musiclib']
        result = solve(source, seed=case['seed'], max_solutions=config['max_solutions'], max_nodes=config['max_nodes'])
        if not result.feasible:
            raise ValueError(result.record['stop'])
        chosen = result.candidates[0]
        target = source.orchestrate(dict(zip(names, case['target'], strict=True)))
        evidence = verify_plan(target, chosen.score, chosen.harmony)
        return dict(source=extract(chosen.score, chosen.evidence), target=extract(chosen.score, evidence))
    return render


def release(engine):
    if engine == 'musiclang':
        return '0.26.0'
    import tomllib
    project = Path(__file__).resolve().parents[1] / 'pyproject.toml'
    return tomllib.loads(project.read_text(encoding='utf-8'))['project']['version']


def metadata(engine, start, count):
    return dict(task='patternator', engine=engine, version=release(engine), config=CONFIG[engine],
                start=start, count=count, unit='quarter', pitch='sounding_midi')


def run(engine, start, count):
    import resource
    if engine == 'musiclang' and version(engine) != release(engine):
        raise ValueError('expected MusicLang 0.26.0')
    render = musiclib_renderer() if engine == 'musiclib' else musiclang_renderer()
    rows = []
    for seed in range(start, start + count):
        case = inputs(seed)
        start_ns = perf_counter_ns()
        try:
            output = render(case)
            error = None
        except Exception as exc:
            output, error = None, repr(exc)
        elapsed = perf_counter_ns() - start_ns
        rows.append(dict(case=case, output=output, elapsed_ns=elapsed, error=error,
                         passed=digest(output) == digest(expected(case))))
    return dict(**metadata(engine, start, count), rows=rows, python=platform.python_version(),
                peak_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


def compare(reports, start, count):
    for engine, report in zip(CONFIG, reports, strict=True):
        if any(report.get(k) != v for k, v in metadata(engine, start, count).items()):
            raise ValueError('mismatched peer run')
        for seed, row in zip(range(start, start + count), report['rows'], strict=True):
            case = inputs(seed)
            passed = digest(row['output']) == digest(expected(case))
            if (digest(case) != digest(row['case']) or row['passed'] is not passed
                    or (row['error'] is not None) != (row['output'] is None)
                    or type(row['elapsed_ns']) is not int or row['elapsed_ns'] < 0):
                raise ValueError(f'invalid peer witness at {seed}')
    pairs = [dict(seed=a['case']['seed'], musiclib=a['passed'], musiclang=b['passed'],
                  both=a['passed'] and b['passed'], delta_ns=a['elapsed_ns'] - b['elapsed_ns'])
             for a, b in zip(*(report['rows'] for report in reports), strict=True)]
    return dict(task='patternator', hashes=list(map(digest, reports)), summary=list(map(summarize, reports)),
                both=sum(p['both'] for p in pairs), pairs=pairs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('engine', choices=(*CONFIG, 'compare'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reports', type=Path, nargs=2, metavar=('MUSICLIB', 'MUSICLANG'))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=240)
    args = parser.parse_args()
    if args.start < 0 or args.count <= 0 or (args.engine == 'compare') != bool(args.reports):
        parser.error('nonnegative start, positive count and two reports for comparison only')
    if args.reports:
        result = compare([json.loads(path.read_bytes()) for path in args.reports], args.start, args.count)
        summary = result['summary']
    else:
        result = run(args.engine, args.start, args.count)
        summary = [summarize(result)]
    with args.output.open('x', encoding='utf-8') as stream:
        json.dump(result, stream, separators=(',', ':'))
    print(json.dumps(summary))
    return int(any(item['passed'] != item['count'] for item in summary))


if __name__ == '__main__':
    raise SystemExit(main())
