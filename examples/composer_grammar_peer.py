import argparse
from ast import literal_eval
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

from Services.Composer import Grammar


JAVA = '''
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
            System.out.println("sample=" + grammar.run(0, length, null, false, true, length));
        }
    }
}
'''


def native(java, classpath, source, beats, count, recursive, seeds):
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
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise RuntimeError(result.stderr[-1200:])
        samples = [s[8:-1].split() for s in result.stdout.splitlines() if s.startswith('sample=(') and s.endswith(')')]
        if len(samples) != count:
            raise ValueError('missing native samples: ' + result.stdout[:240])
        return samples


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
        return grammar.sample(seed=seed, attempts=1)[1]
    except ValueError as exc:
        prefix = 'grammar sampling budget exhausted: '
        if not str(exc).startswith(prefix):
            raise
        cuts = literal_eval(str(exc).removeprefix(prefix))
        if len(cuts) != 1 or sum(cuts.values()) != 1:
            raise
        return dict(version=grammar.version, seed=seed, attempts=1, cuts=cuts, error=str(exc))


def rejection(row, beats):
    if sum(d for _, d in row) != beats:
        return 'length'
    if ''.join(k for k, _ in row).rstrip('R').endswith('A'):
        return 'approach_without_target'
    return None


def distribution(rows):
    counts = Counter((len(row), any(k == 'A' for k, _ in row), any(k == 'R' for k, _ in row)) for row in rows)
    return {str(k): v for k, v in sorted(counts.items())}


def rejection_difference(trials, paired):
    count = len(trials)
    native_flags = [int(t['native_cut'] is not None) for t in trials]
    musiclib_flags = [int(t['musiclib_cut'] is not None) for t in trials]
    differences = [m - n for m, n in zip(musiclib_flags, native_flags, strict=True)]
    seed, repetitions = 538, 4000
    rng = Random(seed)
    if paired:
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
    for index, (tokens, record) in enumerate(zip(foreign, records, strict=True)):
        row = [decoded(t) for t in tokens]
        left_cut = rejection(row, beats)
        if left_cut is None:
            valid.append(row)
        right_cut = None
        if 'error' in record:
            right_cut, = record['cuts']
        else:
            events = [(role, Fraction(*dur)) for role, dur in record['events']]
            if rejection(events, beats) is not None:
                raise ValueError(('invalid accepted derivation', record['seed']))
            ours.append(events)
        trials.append(dict(index=index, native_seed=record['seed'] if paired else None,
                           musiclib_seed=record['seed'], native_cut=left_cut, musiclib_cut=right_cut))
    left, right = distribution(valid), distribution(ours)
    distance = None
    if valid and ours:
        distance = sum(abs(left.get(k, 0) / len(valid) - right.get(k, 0) / len(ours))
                       for k in sorted(left.keys() | right.keys())) / 2
    summary = dict(total_variation=distance, rejection_difference=rejection_difference(trials, paired))
    for engine in ('native', 'musiclib'):
        cuts = Counter(t[engine + '_cut'] for t in trials if t[engine + '_cut'] is not None)
        summary[engine + '_samples'] = len(trials)
        summary[engine + '_cuts'] = dict(cuts)
        summary[engine + '_rejected'] = cuts.total()
        summary[engine + '_rejection_rate'] = cuts.total() / len(trials)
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
    parser.add_argument('--recursive', action='store_true')
    parser.add_argument('--paired-seeds', action='store_true', help='reset OpenJDK Math.random before each Grammar.run')
    parser.add_argument('--seed', type=int, default=0, help='seed for drawing trial seeds, or first Composer seed in independent mode')
    args = parser.parse_args()
    if args.count < 1:
        parser.error('positive sample count required')
    text = args.grammar.read_text(encoding='utf-8')
    version = hashlib.sha256(text.encode()).hexdigest()
    # Consecutive Java seeds correlate strongly on the first draw.
    seeds = (Random(args.seed).sample(range(1 << 48), args.count) if args.paired_seeds
             else range(args.seed, args.seed + args.count))
    args.output.mkdir()
    for beats in ((3, 4, 8) if args.recursive else (2, 4)):
        start = 'P' if args.recursive else f'Seg{beats}'
        grammar = Grammar.from_improvisor(text, start=start, length=beats, version=version, depth=16)
        foreign = native(args.java, args.classpath, text, beats, args.count, args.recursive,
                         seeds if args.paired_seeds else None)
        save(args.output / f'native{beats}.json', foreign)
        records = [attempt(grammar, seed) for seed in seeds]
        save(args.output / f'musiclib{beats}.json', records)
        summary, trials, left, right = compare(foreign, records, beats, args.paired_seeds)
        summary.update(beats=beats, start=start, version=version, seed=args.seed, paired_seeds=args.paired_seeds)
        save(args.output / f'trials{beats}.json', trials)
        save(args.output / f'distribution{beats}.json', dict(summary, native=left, musiclib=right))
        print(json.dumps(summary), flush=True)


if __name__ == '__main__':
    main()
