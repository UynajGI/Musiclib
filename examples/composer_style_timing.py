import argparse
from collections import Counter
import hashlib
import json
from math import ceil, isfinite
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
from time import monotonic, perf_counter_ns, sleep

from examples.composer_style_peer import BAR, CONTEXTS, VOICES, base_plan, measure
from Services.Composer import solve, verify_plan
from Services.Composer.weighted_accompaniment import styled_accompaniment


METHODS = ('native', 'solve', 'direct')
PHASES = ('model_ns', 'render_ns', 'encode_ns', 'total_ns')


def sample(method, style, context, seed):
    from examples.composer_style_peer import score_events
    from Services.Composer import realize_accompaniment

    start = perf_counter_ns()
    plan, draws = styled_accompaniment(base_plan(context, styled=True), 'bass', VOICES,
                                       ['ride', 'comp'], style=style, seed=seed)
    modeled = perf_counter_ns()
    if method == 'direct':
        score, harmony = realize_accompaniment(plan)
    elif method == 'solve':
        result = solve(plan, seed=seed, max_solutions=1, timeout_ms=5000)
        if not result.feasible:
            raise ValueError(result.record['stop'])
        candidate = result.candidates[0]
        score, harmony = candidate.score, candidate.harmony
        if verify_plan(plan, score, harmony)['status'] != 'passed':
            raise ValueError('unverified accompaniment')
    else:
        raise ValueError('unknown accompaniment method')
    if harmony != context['symbols']:
        raise ValueError('unexpected harmony')
    rendered = perf_counter_ns()
    events = score_events(plan, score, context)
    done = perf_counter_ns()
    return dict(seed=seed, events=events, ticks=BAR * len(harmony), draws=draws,
                model_ns=modeled-start, render_ns=rendered-modeled, encode_ns=done-rendered, total_ns=done-start)


def worker(method, style, key, first, count):
    for seed in range(int(first), int(first)+int(count)):
        try:
            record = sample(method, style, CONTEXTS[key], seed)
        except Exception as exc:
            record = dict(seed=seed, error=repr(exc))
        print('timed=' + json.dumps(record, separators=(',', ':')), flush=True)


def parse_records(lines, context, first, count, failure):
    records = []
    for line in lines:
        if not line.startswith('timed='):
            continue
        if len(records) == count:
            raise ValueError('extra sample')
        expected = first + len(records)
        try:
            row = json.loads(line[6:])
            if row['seed'] != expected:
                raise ValueError('wrong sample seed')
            if 'error' in row:
                row['status'] = 'failed'
            else:
                if row['ticks'] != BAR * len(context['chords']):
                    raise ValueError('wrong duration')
                if (any(type(row[k]) is not int or row[k] < 0 for k in PHASES)
                        or sum(row[k] for k in PHASES[:3]) != row['total_ns']):
                    raise ValueError('invalid timing')
                measure([row['events']], context)
                row['status'] = 'feasible'
        except (ValueError, TypeError, KeyError) as exc:
            row = dict(seed=expected, status='invalid', error=repr(exc))
        records.append(row)
    if len(records) < count:
        records.append(dict(seed=first+len(records), status=failure or 'missing'))
        records.extend(dict(seed=seed, status='not_run') for seed in range(first+len(records), first+count))
    return records


def run_process(command, folder, timeout):
    env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1',
               PYTHONHASHSEED='0', PYTHONDONTWRITEBYTECODE='1', TMPDIR=str(folder))
    with (folder/'stdout.log').open('w') as out, (folder/'stderr.log').open('w') as err:
        start = perf_counter_ns()
        deadline = monotonic()+timeout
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
        elapsed = perf_counter_ns()-start
        proc.returncode = os.waitstatus_to_exitcode(status)
    return dict(returncode=proc.returncode, timeout=expired, wall_ns=elapsed, rss_kib=usage.ru_maxrss,
                cpu_seconds=usage.ru_utime + usage.ru_stime)


def batch(args, method, style, key, first, count):
    folder = args.output/f'{style}-{key}-{method}-{first}'
    folder.mkdir()
    context = CONTEXTS[key]
    if method == 'native':
        source = str(args.bossa) if style == 'bossa' else '-'
        command = [args.java, '-Djava.awt.headless=true', '-Duser.home='+str(folder),
                   '--add-opens=java.base/java.lang=ALL-UNNAMED', '-XX:ActiveProcessorCount=1',
                   '-Dmusiclib.seedStart='+str(first), '-cp', str(args.output)+os.pathsep+args.classpath,
                   'StylePeer', str(args.root), str(count), source, *context['chords']]
    else:
        command = [sys.executable, '-B', '-m', 'examples.composer_style_timing', 'worker', method, style,
                   key, str(first), str(count)]
    try:
        metrics = run_process(command, folder, args.timeout)
        error = 'timeout' if metrics['timeout'] else 'failed' if metrics['returncode'] else None
        with (folder/'stdout.log').open(encoding='utf-8', errors='replace') as stream:
            rows = parse_records(stream, context, first, count, error)
    except (OSError, ValueError) as exc:
        metrics = dict(returncode=None, timeout=False, error=repr(exc))
        rows = parse_records([], context, first, count, 'failed')
    result = dict(method=method, style=style, key=key, first_seed=first, command=command, process=metrics,
                  records=rows)
    (folder/'batch.json').write_text(json.dumps(result), encoding='utf-8')
    return result


def quantiles(values):
    xs = sorted(values)
    return dict(n=len(xs), median=median(xs) if xs else None, p95=xs[ceil(.95*len(xs))-1] if xs else None)


def summary(batches):
    rows = [row for b in batches for row in b['records']]
    good = [row for row in rows if row['status'] == 'feasible']
    processes = [b['process'] for b in batches]
    return dict(requested=len(rows), feasible=len(good), feasible_rate=len(good)/len(rows) if rows else None,
                statuses=Counter(row['status'] for row in rows), processes=len(processes),
                process_failures=sum(p['returncode'] != 0 or p['timeout'] for p in processes),
                sample={k: quantiles(row[k] for row in good) for k in PHASES},
                batch={k: quantiles(p[k] for p in processes if k in p) for k in ('wall_ns', 'rss_kib', 'cpu_seconds')})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--javac', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--bossa', type=Path, required=True)
    parser.add_argument('--count', type=int, default=128)
    parser.add_argument('--batch-size', type=int, default=16)
    parser.add_argument('--seed-start', type=int, default=0)
    parser.add_argument('--timeout', type=float, default=180)
    parser.add_argument('--cpu', type=int, required=True)
    args = parser.parse_args()
    if min(args.count, args.batch_size, args.timeout) <= 0 or not isfinite(args.timeout):
        parser.error('positive sample count, batch size and finite timeout required')
    if args.seed_start < 0 or args.seed_start + args.count > 2**63:
        parser.error('seed range must fit nonnegative Java long values')
    os.sched_setaffinity(0, {args.cpu})
    args.root, args.output, args.bossa = args.root.resolve(), args.output.resolve(), args.bossa.resolve()
    args.classpath = os.pathsep.join(str(Path(p).resolve()) for p in args.classpath.split(os.pathsep))
    args.output.mkdir()
    driver = Path(__file__).with_name('StylePeer.java').resolve()
    subprocess.run([args.javac, '-proc:none', '-cp', args.classpath, '-d', args.output, driver], check=True)
    os.environ['PYTHONPATH'] = str(driver.parents[1]) + os.pathsep + os.environ.get('PYTHONPATH', '')
    sources = [driver, Path(__file__), driver.with_name('composer_style_peer.py'), args.bossa,
               args.root/'vocab/My.voc', args.root/'vocab/My.prefs', args.root/'src/imp/style/Style.java']
    metadata = dict(args=vars(args), contexts=CONTEXTS,
                    sources={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
                    native_seed_scope=['Style.gen', 'BassPattern.gen', 'Math.random'],
                    seed_scope='Paired integer labels, independent draws across engines.',
                    render_scope='Java Style.render; Musiclib verified symbolic score. Common checks outside timing.',
                    batch_scope='One process per batch including startup, loading and output. Compilation excluded.')
    (args.output/'inputs.json').write_text(json.dumps(metadata, default=str, indent=2), encoding='utf-8')
    runs = []
    for style in ('swing', 'bossa'):
        for key in CONTEXTS:
            for offset in range(0, args.count, args.batch_size):
                pivot = len(runs)//len(METHODS) % len(METHODS)
                for method in METHODS[pivot:]+METHODS[:pivot]:
                    runs.append(batch(args, method, style, key, args.seed_start+offset,
                                      min(args.batch_size, args.count-offset)))
    report = {m: summary([b for b in runs if b['method'] == m]) for m in METHODS}
    by_case = {f'{s}-{k}-{m}': summary([b for b in runs if (b['style'], b['key'], b['method']) == (s, k, m)])
               for s in ('swing', 'bossa') for k in CONTEXTS for m in METHODS}
    (args.output/'summary.json').write_text(json.dumps(dict(methods=report, by_case=by_case), indent=2),
                                            encoding='utf-8')
    if any(item['process_failures'] or item['feasible'] != item['requested'] for item in report.values()):
        raise SystemExit(1)


if __name__ == '__main__':
    if sys.argv[1:2] == ['worker']:
        worker(*sys.argv[2:])
    else:
        main()
