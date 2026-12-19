import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import ceil, isfinite
import os
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import sys
from time import monotonic, perf_counter_ns, sleep

from examples.composer_enclosure_peer import (
    CHORDS, CONTEXTS, PATTERNS, REGISTER, SEED_SCOPE, compile_driver, compose, inspect, melody,
    native_body, native_command, plan_for, verify_plan,
)


JAVA = ('wide', 'narrow')
PYTHON = ('approach', 'phrase', 'propose')
METHODS = JAVA + PYTHON
SUCCESS = {'resolved': ('single', 'up', 'down'), 'enclosed': ('up', 'down')}
TIMES = ('model_ns', 'render_ns', 'encode_ns', 'solve_ns', 'verify_ns', 'total_ns')


def worker(method, name, context, first, count):
    for seed in range(int(first), int(first) + int(count)):
        times = {}
        try:
            row = compose(context, PATTERNS[name], method, seed, timings_ns=times)
            row.update(context=context, total_ns=sum(times.values()), **{k+'_ns': v for k, v in times.items()})
        except Exception as exc:
            row = dict(seed=seed, context=context, error=repr(exc))
        print('timed=' + json.dumps(row, separators=(',', ':')), flush=True)


def classify(row, method, name, context, seed):
    if type(row['seed']) is not int or row['seed'] != seed or row['context'] != context:
        raise ValueError('sample identity mismatch')
    if 'error' in row:
        return 'failed'
    phases = ('model_ns', 'render_ns', 'encode_ns') if method in JAVA else ('model_ns', 'solve_ns', 'verify_ns')
    if (any(type(row[k]) is not int or row[k] < 0 for k in (*phases, 'total_ns'))
            or sum(row[k] for k in phases) != row['total_ns']):
        raise ValueError('invalid sample timing')
    pattern, events = PATTERNS[name], row['events']
    status = inspect(context, pattern, events)
    if method in JAVA:
        return status
    direction = 1 if seed % 2 == 0 else -1
    harmony = [CHORDS[k][0] for k in context.split(',')]
    plan = plan_for(context, pattern, method, direction)
    if (row['direction'] != direction or row['harmony'] != harmony or events != melody(row['score'])
            or verify_plan(plan, row['score'], harmony)['status'] != 'passed'):
        raise ValueError('independent full score check failed')
    i = pattern.split().index('A8')
    if status in SUCCESS['resolved'] and events[i+1][0] - events[i][0] != direction:
        raise ValueError('wrong approach direction')
    return status


def parse(lines, method, name, context, first, count, failure):
    rows = []
    for line in lines:
        if not line.startswith('timed='):
            continue
        if len(rows) >= count:
            raise ValueError('extra sample')
        seed = first + len(rows)
        try:
            row = json.loads(line[6:])
            row['status'] = classify(row, method, name, context, seed)
        except (KeyError, ValueError, IndexError, TypeError, ArithmeticError) as exc:
            row = dict(seed=seed, context=context, status='invalid', error=repr(exc), raw=line.rstrip())
        rows.append(row)
    if len(rows) < count:
        rows.append(dict(seed=first+len(rows), context=context, status=failure or 'missing'))
        rows.extend(dict(seed=i, context=context, status='not_run') for i in range(first+len(rows), first+count))
    return rows


def run_process(command, folder, timeout):
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
               PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', TMPDIR=str(folder),
               PYTHONPATH=str(Path(__file__).resolve().parents[1]) + os.pathsep + os.environ.get('PYTHONPATH', ''))
    with (folder/'stdout.log').open('w') as out, (folder/'stderr.log').open('w') as err:
        start = perf_counter_ns()
        deadline = monotonic() + timeout
        proc = subprocess.Popen(command, stdout=out, stderr=err, env=env, cwd=folder)
        expired = False
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                break
            if monotonic() >= deadline:
                expired = True
                proc.kill()
                _, status, usage = os.wait4(proc.pid, 0)
                break
            sleep(.001)
        elapsed = perf_counter_ns() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
    return dict(returncode=proc.returncode, timeout=expired, wall_ns=elapsed, rss_kib=usage.ru_maxrss,
                cpu_seconds=usage.ru_utime + usage.ru_stime)


def batch(args, method, name, context, first, count):
    folder = args.output / f'{name}-{context}-{method}-{first}'
    folder.mkdir()
    if method in JAVA:
        body = native_body(PATTERNS[name], method == 'narrow')
        command = native_command(args, folder, body, first, count, context)
    else:
        command = [sys.executable, '-B', '-m', 'examples.composer_enclosure_timing', 'worker', method,
                   name, context, str(first), str(count)]
    try:
        process = run_process(command, folder, args.timeout)
        failure = 'timeout' if process['timeout'] else 'failed' if process['returncode'] else None
        with (folder/'stdout.log').open(encoding='utf-8', errors='replace') as stream:
            rows = parse(stream, method, name, context, first, count, failure)
    except (OSError, ValueError) as exc:
        process = dict(returncode=None, timeout=False, error=repr(exc))
        rows = parse([], method, name, context, first, count, 'failed')
    result = dict(method=method, pattern=name, context=context, first=first, count=count,
                  command=command, process=process, rows=rows)
    (folder/'batch.json').write_text(json.dumps(result), encoding='utf-8')
    return result


def quantiles(values):
    xs = sorted(values)
    if not xs:
        return dict(n=0, median=None, p95=None, maximum=None)
    return dict(n=len(xs), median=median(xs), p95=xs[ceil(.95*len(xs))-1], maximum=xs[-1])


def indices(batches):
    data = {method: {} for method in METHODS}
    for b in batches:
        group = data[b['method']]
        if [r['seed'] for r in b['rows']] != list(range(b['first'], b['first'] + b['count'])):
            raise ValueError('missing seed or wrong order')
        for r in b['rows']:
            key = b['pattern'], b['context'], r['seed']
            if key in group:
                raise ValueError('duplicate sample')
            group[key] = r
    if any(group.keys() != data[METHODS[0]].keys() for group in data.values()):
        raise ValueError('unpaired samples')
    return data


def paired(left, right, statuses):
    if left.keys() != right.keys() or not left:
        raise ValueError('unpaired samples')
    diffs = defaultdict(int)
    for key, row in left.items():
        diffs[key[2]] += (row['status'] in statuses) - (right[key]['status'] in statuses)
    blocks = [diffs[seed] for seed in sorted(diffs)]
    rng = Random(0)
    draws = sorted(sum(rng.choices(blocks, k=len(blocks))) / len(left) for _ in range(10000))
    return dict(difference=sum(blocks)/len(left), ci95=[draws[249], draws[9749]], pairs=len(left), seeds=len(blocks))


def summarize(batches):
    data = indices(batches)
    summaries = {}
    for m, group in data.items():
        rows = list(group.values())
        counts = Counter(row['status'] for row in rows)
        procs = [b['process'] for b in batches if b['method'] == m]
        totals = {k: sum(counts[s] for s in statuses) for k, statuses in SUCCESS.items()}
        summaries[m] = dict(requested=len(rows), outcomes=counts, **totals,
                            rates={k: v/len(rows) for k, v in totals.items()}, processes=len(procs),
                            process_failures=sum(p['returncode'] != 0 or p['timeout'] for p in procs),
                            sample_ms={k[:-3]: quantiles(r[k]/1e6 for r in rows if k in r) for k in TIMES},
                            wall_ms=quantiles(p['wall_ns']/1e6 for p in procs if 'wall_ns' in p),
                            rss_kib=quantiles(p['rss_kib'] for p in procs if 'rss_kib' in p))
    differences = {f'{m}-{j}': {k: paired(data[m], data[j], statuses) for k, statuses in SUCCESS.items()}
                   for m in PYTHON for j in JAVA}
    return dict(methods=summaries, differences=differences)


def signature(data):
    return {m: {key: {k: v for k, v in row.items() if k not in TIMES} for key, row in rows.items()}
            for m, rows in data.items()}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def replay(root):
    meta = json.loads((root/'inputs.json').read_text())
    if any(digest(Path(p)) != expected for p, expected in meta['sha256'].items()):
        raise ValueError('input hash mismatch')
    batches = []
    for path in sorted(root.glob('*/batch.json')):
        b = json.loads(path.read_text())
        p = b['process']
        if p['returncode'] is not None:
            failure = 'timeout' if p['timeout'] else 'failed' if p['returncode'] else None
            with path.with_name('stdout.log').open(encoding='utf-8', errors='replace') as stream:
                rows = parse(stream, b['method'], b['pattern'], b['context'], b['first'], b['count'], failure)
            if rows != b['rows']:
                raise ValueError('raw sample mismatch')
        batches.append(b)
    data = indices(batches)
    expected = {(n, c, s) for n in PATTERNS for c in CONTEXTS for s in range(meta['first'], meta['first']+meta['count'])}
    if any(group.keys() != expected for group in data.values()):
        raise ValueError('incomplete rerun')
    if summarize(batches) != json.loads((root/'summary.json').read_text()):
        raise ValueError('inconsistent timing or feasibility report')
    return signature(data)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--javac', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--count', type=int, default=30)
    parser.add_argument('--seed-start', type=int, default=0)
    parser.add_argument('--batch-size', type=int, default=10)
    parser.add_argument('--timeout', type=float, default=180)
    parser.add_argument('--compare', type=Path)
    parser.add_argument('--random-mode', choices=SEED_SCOPE, default='native')
    args = parser.parse_args()
    if min(args.count, args.batch_size, args.timeout) <= 0 or not isfinite(args.timeout):
        parser.error('positive sample count, batch size and finite timeout required')
    if args.seed_start < 0 or args.seed_start + args.count > 2**63:
        parser.error('expected nonnegative Java long seeds')
    if args.compare:
        reference = json.loads((args.compare/'inputs.json').read_text(encoding='utf-8'))
        if reference.get('random_mode') != args.random_mode:
            parser.error('comparison requires the same random mode')
        if (reference['first'], reference['count']) != (args.seed_start, args.count):
            parser.error('comparison requires the same sample indices')
    os.sched_setaffinity(0, {args.cpu})
    args.root, args.output = args.root.resolve(), args.output.resolve()
    args.classpath = os.pathsep.join(str(Path(p).resolve()) for p in args.classpath.split(os.pathsep))
    args.output.mkdir()
    sources = compile_driver(args) + [Path(__file__).resolve(), Path(__file__).with_name('composer_enclosure_peer.py'),
                                      args.root/'src/imp/lickgen/LickGen.java', args.root/'vocab/My.voc',
                                      args.root/'vocab/My.prefs', args.root/'grammars/chord+approach.grammar']
    sources.extend(p for path in [args.output, *args.classpath.split(os.pathsep)]
                   for name in ('LickGen.class', 'NoteChooser.class')
                   if (p := Path(path)/'imp/lickgen'/name).is_file())
    meta = dict(first=args.seed_start, count=args.count, batch_size=args.batch_size, cpu=args.cpu, timeout=args.timeout,
                random_mode=args.random_mode, random_source_patch=str(args.random_patch),
                random_source_sha256=args.random_source_sha256, random_compiled_sha256=args.random_compiled_sha256,
                patterns=PATTERNS, contexts=CONTEXTS, register=REGISTER, classpath=args.classpath,
                sha256={str(p): digest(p) for p in sources}, seed_scope=SEED_SCOPE[args.random_mode],
                failure_denominator='Every requested seed remains in outcomes, including failed, invalid, timeout and not_run.',
                difference='Musiclib minus Java. Paired percentile bootstrap by sample index, 10000 draws, RNG seed 0',
                timing='All timed samples including out-of-range. Common checks outside sample time.')
    (args.output/'inputs.json').write_text(json.dumps(meta, indent=2), encoding='utf-8')
    batches = []
    for name in PATTERNS:
        for context in CONTEXTS:
            for offset in range(0, args.count, args.batch_size):
                pivot = len(batches)//len(METHODS) % len(METHODS)
                for method in METHODS[pivot:] + METHODS[:pivot]:
                    batches.append(batch(args, method, name, context, args.seed_start+offset,
                                         min(args.batch_size, args.count-offset)))
    summary = summarize(batches)
    (args.output/'summary.json').write_text(json.dumps(summary, indent=2), encoding='utf-8')
    if args.compare:
        original = replay(args.compare.resolve())
        repeated = replay(args.output)
        matches = {m: sum(row == original[m].get(k) for k, row in group.items()) for m, group in repeated.items()}
        equal = original == repeated
        result = dict(random_mode=args.random_mode, cross_process_replay=True, matches=matches,
                      equal=equal, reference=str(args.compare.resolve()),
                      deterministic_required=args.random_mode == 'adapted')
        (args.output/'replay.json').write_text(json.dumps(result, indent=2), encoding='utf-8')
        if args.random_mode == 'adapted' and not equal:
            raise SystemExit('adapted random mode is not reproducible')
    if any(s['process_failures'] or any(k in s['outcomes'] for k in ('invalid', 'failed', 'missing', 'not_run'))
           for s in summary['methods'].values()):
        raise SystemExit('generation failures recorded')


if __name__ == '__main__':
    if sys.argv[1:2] == ['worker']:
        worker(*sys.argv[2:])
    else:
        main()
