import argparse
import json
import math
from pathlib import Path
import platform
import random
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from examples.composer_peers import digest, summarize


RATIOS = [((1, 1),), ((16, 15), (256, 243)), ((9, 8), (10, 9)), ((6, 5), (32, 27)),
          ((5, 4), (81, 64)), ((4, 3), (27, 20)), ((45, 32), (64, 45)), ((3, 2), (40, 27)),
          ((8, 5), (128, 81)), ((5, 3), (27, 16)), ((9, 5), (16, 9)), ((15, 8), (243, 128))]
NATURALS = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
ENGINES = ('musiclib', 'music21')


def inputs(seed):
    rng = random.Random(seed)
    ratios = [list(rng.choice(options)) for options in RATIOS]
    notes = [['C', 0, 4], ['B', 1, 3], ['B', 0, 3], ['C', -1, 4], ['C', 1, 4], ['D', -1, 4],
             ['F', 1, 4], ['G', -1, 4]]
    for letter, alter in [('D', 0), ('E', -1), ('E', 0), ('F', 0), ('G', 0), ('A', -1), ('A', 0), ('B', -1)]:
        notes.append([letter, alter, rng.choice([3, 4, 5])])
    rng.shuffle(notes)
    return dict(seed=seed, tonic=57 + seed % 12, ratios=ratios, notes=notes)


def expected(case):
    result = []
    for letter, alter, octave in case['notes']:
        key = 12 * (octave + 1) + NATURALS[letter] + alter
        degree = (key - case['tonic']) % 12
        num, den = case['ratios'][degree]
        cents = 1200 * (math.log2(num) - math.log2(den)) - 100 * degree
        hz = 440 * 2 ** ((100 * (key - 69) + cents) / 1200)
        result.append(dict(pitch=[letter, alter, octave], hz=hz, cents=cents))
    return result


def symbolic_tuning(case):
    from Services.Composer.native_audio import native_tuning
    tune = native_tuning(dict(tonic=case['tonic'], degree_set=range(12), ratios=case['ratios']))
    result = []
    for letter, alter, octave in case['notes']:
        hz, cents = tune(dict(letter=letter, alter=alter, octave=octave))
        result.append(dict(pitch=[letter, alter, octave], hz=hz, cents=cents))
    return result


def musiclib_renderer():
    from Services.Composer import build_score
    from Services.Composer.native_audio import native_mode

    def render(case):
        line = [dict(pitch=dict(letter=letter, alter=alter, octave=octave), duration=[1, 4])
                for letter, alter, octave in case['notes']]
        score = build_score([line])
        rule = dict(tonic=case['tonic'], degree_set=list(range(12)), ratios=case['ratios'])
        with TemporaryDirectory() as output:
            report = native_mode(dict(score=score), Path(output), 150, rule)
        result = []
        for event, measured in zip(score['voices'][0], report['pitches'], strict=True):
            if event['id'] != measured['event_id']:
                raise ValueError('mismatched native pitch measurement')
            p = event['pitch']
            result.append(dict(pitch=[p['letter'], p['alter'], p['octave']], hz=measured['target_hz'],
                               cents=-measured['exchange_error_cents'], measured_hz=measured['measured_hz']))
        return result
    return render


def music21_renderer():
    from music21 import pitch
    from music21.scale.scala import ScalaPitch

    def render(case):
        offsets = [ScalaPitch(f'{a}/{b}').parse() - degree * 100
                   for degree, (a, b) in enumerate(case['ratios'])]
        result = []
        for letter, alter, octave in case['notes']:
            p = pitch.Pitch(step=letter, accidental=alter, octave=octave)
            p.microtone = offsets[(p.midi - case['tonic']) % 12]
            result.append(dict(pitch=[p.step, p.accidental.alter if p.accidental else 0, p.octave],
                               hz=p.frequency, cents=p.microtone.cents))
        return result
    return render


def errors(engine, case, output):
    peaks = {'hz': 0, 'cents': 0}
    if engine == 'musiclib':
        peaks['audio_cents'] = 0
    for note, target in zip(output, expected(case), strict=True):
        if note['pitch'] != target['pitch']:
            raise ValueError('pitch spelling changed')
        for field in ('hz', 'cents'):
            value = note[field]
            if type(value) not in (int, float) or not math.isfinite(value):
                raise ValueError('invalid target')
            peaks[field] = max(peaks[field], abs(value - target[field]))
        if engine == 'musiclib':
            measured = note['measured_hz']
            if type(measured) not in (int, float) or not math.isfinite(measured) or measured <= 0:
                raise ValueError('invalid measured frequency')
            peaks['audio_cents'] = max(peaks['audio_cents'], abs(1200 * math.log2(measured / target['hz'])))
    if peaks['hz'] > 1e-6 or peaks['cents'] > 1e-6 or peaks.get('audio_cents', 0) > 1:
        raise ValueError(f'tuning mismatch: {peaks}')
    return peaks


def run(engine, start, count):
    import resource
    if engine == 'music21':
        from importlib.metadata import version
        release = version('music21')
        render = music21_renderer()
    else:
        release = next(line.split('"')[1] for line in (Path(__file__).resolve().parents[1] / 'pyproject.toml')
                       .read_text().splitlines() if line.startswith('version = '))
        render = symbolic_tuning
        audio = musiclib_renderer()
    rows = []
    for seed in range(start, start + count):
        case = inputs(seed)
        row = dict(case=case, passed=False)
        t = perf_counter_ns()
        try:
            row['output'] = render(case)
            row['elapsed_ns'] = perf_counter_ns() - t
        except Exception as error:
            row.update(elapsed_ns=perf_counter_ns() - t, error=repr(error))
        rows.append(row)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    for row in rows:
        if 'error' in row:
            continue
        try:
            if engine == 'musiclib':
                t = perf_counter_ns()
                measured = audio(row['case'])
                row['audio_ns'] = perf_counter_ns() - t
                for target, event in zip(row['output'], measured, strict=True):
                    if any(event[k] != value for k, value in target.items()):
                        raise ValueError('native audio target differs from symbolic tuning')
                    target['measured_hz'] = event['measured_hz']
            row['max_errors'] = errors(engine, row['case'], row['output'])
            row['passed'] = True
        except Exception as error:
            row['error'] = repr(error)
    return dict(task='tuning', engine=engine, version=release, python=platform.python_version(),
                start=start, count=count, rows=rows, timing='symbolic_tuning', peak_rss=peak)


def compare(reports, start, count):
    summary = []
    for engine, report in zip(ENGINES, reports, strict=True):
        if report.get('timing') != 'symbolic_tuning':
            raise ValueError('incompatible tuning timing')
        if (report['task'], report['engine'], report['start'], report['count']) != ('tuning', engine, start, count):
            raise ValueError('mismatched tuning report')
        maxima = {}
        for seed, row in zip(range(start, start + count), report['rows'], strict=True):
            case = inputs(seed)
            if row['case'] != case or type(row['elapsed_ns']) is not int or row['elapsed_ns'] < 0:
                raise ValueError(f'invalid tuning witness at {seed}')
            if row['passed'] is False and 'error' in row:
                continue
            if engine == 'musiclib' and (type(row.get('audio_ns')) is not int or row['audio_ns'] < 0):
                raise ValueError('invalid audio duration')
            peaks = errors(engine, case, row['output'])
            if row['passed'] is not True or row['max_errors'] != peaks:
                raise ValueError(f'invalid tuning result at {seed}')
            for name, value in peaks.items():
                maxima[name] = max(maxima.get(name, 0), value)
        summary.append(dict(summarize(report), max_errors=maxima))
    pairs = [dict(seed=a['case']['seed'], passed=a['passed'] and b['passed'])
             for a, b in zip(reports[0]['rows'], reports[1]['rows'], strict=True)]
    return dict(task='tuning', hashes=list(map(digest, reports)), summary=summary, pairs=pairs)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('engine', choices=(*ENGINES, 'compare'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--reports', type=Path, nargs=2)
    parser.add_argument('--start', type=int, default=700)
    parser.add_argument('--count', type=int, default=240)
    args = parser.parse_args()
    if args.count < 1 or (args.engine == 'compare') != bool(args.reports):
        parser.error('positive count and exactly two reports for comparison required')
    result = (compare([json.loads(path.read_bytes()) for path in args.reports], args.start, args.count)
              if args.reports else run(args.engine, args.start, args.count))
    with args.output.open('x', encoding='utf-8') as output:
        json.dump(result, output, separators=(',', ':'), allow_nan=False)
    summary = result['summary'] if args.reports else [summarize(result)]
    print(json.dumps(summary))
    return int(any(s['passed'] != s['count'] for s in summary))


if __name__ == '__main__':
    raise SystemExit(main())
