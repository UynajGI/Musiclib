import argparse
from ast import literal_eval
from collections import Counter
from dataclasses import replace
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from random import Random
import re
import os
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import perf_counter

from Services.Composer import Grammar


JAVA = r'''
import imp.lickgen.Grammar;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Random;
class Sample {
    public static void main(String[] args) throws Exception {
        Grammar grammar = new Grammar(args[0]);
        int length = Integer.parseInt(args[1]);
        int count = Integer.parseInt(args[2]);
        Random generator = null;
        long[] seeds = null;
        if (args.length == 4) {
            var field = Class.forName("java.lang.Math$RandomNumberGeneratorHolder")
                             .getDeclaredField("randomNumberGenerator");
            field.setAccessible(true);
            generator = (Random) field.get(null);
            generator.setSeed(0);
            if (Math.random() != new Random(0).nextDouble())
                throw new IllegalStateException("Math.random seed check failed");
            seeds = Files.readAllLines(Path.of(args[3])).stream().mapToLong(Long::parseLong).toArray();
        }
        for (int i = 0; i < count; i++) {
            if (generator != null) generator.setSeed(seeds[i]);
            try {
                System.out.println("sample=" + grammar.run(0, length, null, false, true, length));
            } catch (Exception | StackOverflowError error) {
                System.out.println("failure=" + error.toString().replace((char) 10, ' ').replace((char) 13, ' '));
            }
        }
    }
}
'''


def run_batch(cmd, timeout):
    process = dict(returncode=None, timeout_seconds=timeout, timed_out=False, stdout='', stderr='', peak_rss_kib=None)
    linux = sys.platform.startswith('linux') and hasattr(os, 'pidfd_open')
    if linux:
        from examples.composer_fux_peer import wait_child
    with TemporaryFile() as stdout, TemporaryFile() as stderr:
        start = perf_counter()
        try:
            with subprocess.Popen(cmd, stdout=stdout, stderr=stderr, start_new_session=linux) as child:
                if linux:
                    process['timed_out'], process['peak_rss_kib'] = wait_child(child, start + timeout)
                else:
                    try:
                        child.wait(timeout=max(0, timeout - (perf_counter() - start)))
                    except subprocess.TimeoutExpired:
                        child.kill()
                        child.wait()
                        process['timed_out'] = True
                process['returncode'] = child.returncode
        except OSError as exc:
            process['stderr'] = str(exc)
        process['seconds'] = perf_counter() - start
        stdout.seek(0)
        stderr.seek(0)
        process['stdout'] = stdout.read().decode('utf-8', errors='replace')
        process['stderr'] += stderr.read().decode('utf-8', errors='replace')
    return process


def composer_worker(path):
    request = json.loads(Path(path).read_bytes())
    seeds = request.pop('seeds')
    grammar = Grammar.from_improvisor(**request)
    if grammar.java_weights is not None and request['start'] != 'P':
        # The segment driver adds a single P production which also draws from Math.random.
        grammar = replace(grammar, start='P', truncate=True,
                          productions={**grammar.productions, 'P': [[1, grammar.start]]},
                          source_lines={**(grammar.source_lines or {}), 'P': [[]]},
                          java_weights={**grammar.java_weights, 'P': [1.0]})
    for seed in seeds:
        print(json.dumps(attempt(grammar, seed), separators=(',', ':')), flush=True)


def composer_batch(text, start, beats, version, seeds, timeout, *, random_mode='python'):
    with TemporaryDirectory() as folder:
        path = Path(folder) / 'request.json'
        save(path, dict(text=text, start=start, length=beats, version=version, depth=16, seeds=list(seeds),
                        random_mode=random_mode))
        code = 'from examples.composer_grammar_peer import composer_worker; import sys; composer_worker(sys.argv[1])'
        process = run_batch([sys.executable, '-c', code, str(path)], timeout)
    rows = [json.loads(line) for line in process['stdout'].split('\n')[:-1]]
    if len(rows) > len(seeds) or any(row['seed'] != seeds[i] for i, row in enumerate(rows)):
        raise ValueError('unexpected Composer sample order')
    if len(rows) < len(seeds):
        status = 'timeout' if process['timed_out'] else 'failed'
        rows.append(dict(status=status, seed=seeds[len(rows)], error='Composer batch interrupted'))
        rows.extend(dict(status='not_run', seed=seed) for seed in seeds[len(rows):])
    return rows, process


def native(java, classpath, source, beats, count, recursive, seeds, timeout):
    with TemporaryDirectory() as folder:
        driver = Path(folder) / 'Sample.java'
        driver.write_text(JAVA, encoding='utf-8')
        rules = Path(folder) / 'segment.grammar'
        if not recursive:
            body = [s for s in source.splitlines() if not s.strip().startswith('(rule (P ')]
            body.append(f'(rule (P Y) (Seg{beats}) 1.0)')
            source = '\n'.join(body) + '\n'
        rules.write_text(source, encoding='utf-8')
        cmd = [java, '-Djava.awt.headless=true', '--class-path', classpath]
        if seeds is not None:
            cmd.append('--add-opens=java.base/java.lang=ALL-UNNAMED')
        cmd.extend([str(driver), str(rules), str(120 * beats), str(count)])
        if seeds is not None:
            seed_file = Path(folder) / 'seeds.txt'
            seed_file.write_text('\n'.join(map(str, seeds)), encoding='ascii')
            cmd.append(str(seed_file))
        process = run_batch(cmd, timeout)
        samples = []
        for line in process['stdout'].splitlines():
            if line.startswith('sample=(') and line.endswith(')'):
                samples.append(dict(status='raw', tokens=line[8:-1].split()))
            elif line.startswith('failure='):
                samples.append(dict(status='failed', error=line[8:]))
        if len(samples) > count:
            raise ValueError('too many native samples')
        if len(samples) < count:
            status = 'timeout' if process['timed_out'] else 'failed'
            samples.append(dict(status=status, error='native batch interrupted', process_record=True))
            samples.extend(dict(status='not_run', error='native batch interrupted') for _ in range(count - len(samples)))
        return samples, process


def decoded(token):
    match = re.fullmatch(r'([CAR])(\d+)(?:/(\d+))?(\.)?', token)
    if not match:
        raise ValueError('unknown terminal ' + token)
    d = Fraction(4, int(match[2]))
    if match[3]:
        d *= Fraction(int(match[3]) - 1, int(match[3]))
    if match[4]:
        d *= Fraction(3, 2)
    return match[1], d


def attempt(grammar, seed):
    try:
        return dict(grammar.sample(seed=seed, attempts=1)[1], status='accepted')
    except Exception as exc:
        prefix = 'grammar sampling budget exhausted: '
        cuts = literal_eval(str(exc).removeprefix(prefix)) if str(exc).startswith(prefix) else {}
        status = 'rejected' if len(cuts) == 1 and sum(cuts.values()) == 1 else 'failed'
        return dict(getattr(exc, 'trace', {}), version=grammar.version, seed=seed, attempts=1, cuts=cuts,
                    status=status, error=f'{type(exc).__name__}: {exc}')


def rejection(row, beats):
    if sum(d for _, d in row) != beats:
        return 'length'
    if ''.join(k for k, _ in row).rstrip('R').endswith('A'):
        return 'approach_without_target'
    return None


def distribution(rows):
    counts = Counter((len(row), any(k == 'A' for k, _ in row), any(k == 'R' for k, _ in row)) for row in rows)
    return {str(k): v for k, v in sorted(counts.items())}


def rejection_difference(trials, paired, outcome):
    count = len(trials)
    native_flags = [int(t['native_status'] != 'accepted' if outcome == 'unsuccessful'
                        else t['native_status'] == outcome) for t in trials]
    musiclib_flags = [int(t['musiclib_status'] != 'accepted' if outcome == 'unsuccessful'
                          else t['musiclib_status'] == outcome) for t in trials]
    differences = [m - n for m, n in zip(musiclib_flags, native_flags, strict=True)]
    seed, repetitions = 538, 4000
    rng = Random(seed)
    if paired and not any(differences):
        draws = [0] * repetitions
    elif paired:
        draws = sorted(sum(rng.choices(differences, k=count)) for _ in range(repetitions))
    else:
        draws = sorted(sum(rng.choices(musiclib_flags, k=count)) - sum(rng.choices(native_flags, k=count))
                       for _ in range(repetitions))
    tail = repetitions // 40
    return dict(musiclib_minus_native=sum(differences) / count,
                ci95=[draws[tail] / count, draws[-1 - tail] / count],
                bootstrap='paired' if paired else 'independent', seed=seed, repetitions=repetitions)


def compare(foreign, records, beats, paired):
    valid, ours, trials = [], [], []
    for index, (raw, record) in enumerate(zip(foreign, records, strict=True)):
        raw = raw if isinstance(raw, dict) else dict(status='raw', tokens=raw)
        row = None
        left_status, left_cut = raw['status'], None
        if left_status == 'raw':
            try:
                row = [decoded(t) for t in raw['tokens']]
                left_cut = rejection(row, beats)
                left_status = 'rejected' if left_cut else 'accepted'
                if left_status == 'accepted':
                    valid.append(row)
            except (ValueError, ZeroDivisionError):
                left_status, left_cut = 'failed', 'invalid_terminal'
        right_status, right_cut = record['status'], None
        events = ([(role, Fraction(*dur)) for role, dur in record['events']] if 'events' in record else None)
        if right_status == 'rejected':
            right_cut, = record['cuts']
        elif right_status == 'accepted':
            right_cut = rejection(events, beats) if events is not None else 'missing_events'
            if right_cut:
                right_status = 'failed'
            else:
                ours.append(events)
        trial = dict(index=index, native_seed=record['seed'] if paired else None,
                     musiclib_seed=record['seed'], native_cut=left_cut, musiclib_cut=right_cut,
                     native_status=left_status, musiclib_status=right_status)
        if paired:
            known = {left_status, right_status} <= {'accepted', 'rejected'}
            trial.update(feasibility_match=left_status == right_status if known else None,
                         cut_match=left_cut == right_cut if known else None,
                         trajectory_match=row == events if known and row is not None and events is not None else None)
        trials.append(trial)
    left, right = distribution(valid), distribution(ours)
    distance = None
    if valid and ours:
        distance = sum(abs(left.get(k, 0) / len(valid) - right.get(k, 0) / len(ours))
                       for k in sorted(left.keys() | right.keys())) / 2
    summary = dict(total_variation=distance, rejection_difference=rejection_difference(trials, paired, 'rejected'),
                   unsuccessful_difference=rejection_difference(trials, paired, 'unsuccessful'))
    if paired:
        for metric in ('feasibility', 'cut', 'trajectory'):
            matches = Counter(t[metric + '_match'] for t in trials)
            summary[metric] = dict(matched=matches[True], mismatched=matches[False], unavailable=matches[None])
    for engine in ('native', 'musiclib'):
        cuts = Counter(t[engine + '_cut'] for t in trials
                       if t[engine + '_status'] == 'rejected')
        outcomes = Counter(t[engine + '_status'] for t in trials)
        summary[engine + '_samples'] = len(trials)
        summary[engine + '_outcomes'] = dict(outcomes)
        summary[engine + '_cuts'] = dict(cuts)
        summary[engine + '_rejected'] = cuts.total()
        summary[engine + '_rejection_rate'] = cuts.total() / len(trials)
        summary[engine + '_unsuccessful_rate'] = 1 - outcomes['accepted'] / len(trials)
    return summary, trials, left, right


def save(path, data):
    with path.open('x', encoding='utf-8') as f:
        json.dump(data, f, separators=(',', ':'))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('grammar', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--count', type=int, default=5000, help='attempts per engine and duration, including rejections')
    parser.add_argument('--batch-timeout', '--native-timeout', type=float, default=180,
                        help='wall-clock seconds per engine and batch, including process startup')
    parser.add_argument('--recursive', action='store_true')
    parser.add_argument('--random-mode', choices=('python', 'java'), default='python',
                        help='Composer draw algorithm. java uses java.util.Random.nextDouble and source weights.')
    parser.add_argument('--paired-seeds', action='store_true', help='reset OpenJDK Math.random before each Grammar.run')
    parser.add_argument('--seed', type=int, default=0, help='seed for drawing trial seeds, or first Composer seed in independent mode')
    args = parser.parse_args()
    if args.count < 1 or not 0 < args.batch_timeout < float('inf'):
        parser.error('positive sample count and finite positive native timeout required')
    text = args.grammar.read_text(encoding='utf-8')
    version = hashlib.sha256(text.encode()).hexdigest()
    # Consecutive Java seeds correlate strongly on the first draw.
    seeds = (Random(args.seed).sample(range(1 << 48), args.count) if args.paired_seeds
             else range(args.seed, args.seed + args.count))
    args.output.mkdir()
    for beats in ((3, 4, 8) if args.recursive else (2, 4)):
        start = 'P' if args.recursive else f'Seg{beats}'
        records, worker = composer_batch(text, start, beats, version, seeds, args.batch_timeout,
                                         random_mode=args.random_mode)
        save(args.output / f'musiclib-process{beats}.json', worker)
        save(args.output / f'musiclib{beats}.json', records)
        foreign, process = native(args.java, args.classpath, text, beats, args.count, args.recursive,
                                  seeds if args.paired_seeds else None, args.batch_timeout)
        save(args.output / f'native{beats}.json', foreign)
        save(args.output / f'native-process{beats}.json', process)
        summary, trials, left, right = compare(foreign, records, beats, args.paired_seeds)
        summary.update(beats=beats, start=start, version=version, seed=args.seed, paired_seeds=args.paired_seeds,
                       random_mode=args.random_mode,
                       seed_scope=('OpenJDK 21 Math.random internal Random reseeded before Grammar.run via --add-opens. '
                                   'Impro-Visor source unchanged.' if args.paired_seeds else
                                   'Unmodified native Math.random without seed control.'),
                       trajectory_scope='Ordered terminal roles and rational durations, including rejected prefixes.',
                       batch_timeout_seconds=args.batch_timeout,
                       timeout_scope='Both processes include startup and output, Java includes source compilation. Interrupted slot recorded, remaining slots not_run.',
                       composer_scope='One Grammar.sample attempt per seed, bounded by depth, events and expansion steps.')
        save(args.output / f'trials{beats}.json', trials)
        save(args.output / f'distribution{beats}.json', dict(summary, native=left, musiclib=right))
        print(json.dumps(summary), flush=True)


if __name__ == '__main__':
    main()
