import argparse
from collections import Counter
from difflib import unified_diff
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from Services.Composer import Grammar, Note, Plan, enclose, solve, verify_plan
from Services.Composer.generator_check import midi


REGISTER = (47, 82)
CONTEXTS = ('C,C', 'C,Dm', 'Dm,C', 'G,C')
CHORDS = {'C': ('I', 36), 'Dm': ('ii', 38), 'G': ('V', 43)}
TONES = {'C': (0, 4, 7), 'Dm': (2, 5, 9), 'G': (7, 11, 2)}
PATTERNS = {'boundary': 'C4 X8 A8 C4 R4', 'internal': 'C4 R4 C8 X8 A8 C8'}


SEED_SCOPE = {
    'native': 'Java uses original random sources. Sample indices label trials and seed Python only.',
    'adapted': 'Each sample seeds Python, Math.random and NoteChooser.',
}
RANDOM_SOURCE = 'new Random()'
SEEDED_RANDOM_SOURCE = 'new Random((long) (Math.random() * 0x1.0p48))'


def random_source_variant(original, mode):
    if mode == 'native':
        return original, '# random_mode=native\n# no source patch applied\n'
    if original.count(RANDOM_SOURCE) != 1:
        raise ValueError('unexpected NoteChooser random source')
    if mode != 'adapted':
        raise ValueError('expected native or adapted random mode')
    adapted = original.replace(RANDOM_SOURCE, SEEDED_RANDOM_SOURCE)
    patch = ''.join(unified_diff(original.splitlines(True), adapted.splitlines(True),
                                 fromfile='NoteChooser.java', tofile='NoteChooser.java.adapted'))
    return adapted, patch


def compile_driver(args):
    driver = Path(__file__).with_name('LickPeer.java').resolve()
    source = args.root / 'src/imp/lickgen/NoteChooser.java'
    original = source.read_bytes().decode('utf-8')
    selected, patch = random_source_variant(original, args.random_mode)
    patch_path = args.output / 'NoteChooser.random-source.patch'
    patch_path.write_bytes(patch.encode())
    sources = [driver]
    if args.random_mode == 'adapted':
        adapted = args.output / source.name
        adapted.write_bytes(selected.encode())
        sources.append(adapted)
    subprocess.run([args.javac, '-proc:none', '-cp', args.classpath, '-d', args.output, *sources], check=True)
    args.random_patch = patch_path
    args.random_source = source
    args.random_source_sha256 = hashlib.sha256(original.encode()).hexdigest()
    args.random_compiled_sha256 = hashlib.sha256(selected.encode()).hexdigest()
    return [*sources, source, patch_path, args.output/'LickPeer.class']


def native_body(pattern, narrow):
    return pattern.replace(' A8', ') (slope -1 1 A8') if narrow else pattern


def native_command(args, home, body, first, count, *contexts):
    return [args.java, '-Djava.awt.headless=true', '-Duser.home=' + str(home), '-XX:ActiveProcessorCount=1',
            '--add-opens=java.base/java.lang=ALL-UNNAMED', '-Dmusiclib.seedStart=' + str(first),
            '-Dmusiclib.seedRandom=' + str(args.random_mode == 'adapted').lower(),
            '-cp', str(args.output.resolve()) + os.pathsep + args.classpath, 'LickPeer', str(args.root.resolve()),
            str(count), *map(str, REGISTER), body, *contexts]


def native(args, pattern, narrow):
    body = native_body(pattern, narrow)
    with TemporaryDirectory() as home:
        command = native_command(args, home, body, args.seed_start, args.count, *CONTEXTS)
        result = subprocess.run(command, capture_output=True, text=True, timeout=180, check=True)
    rows = {key: [] for key in CONTEXTS}
    for line in result.stdout.splitlines():
        if not line.startswith('timed='):
            continue
        row = json.loads(line[6:])
        key = row['context']
        if row['seed'] != args.seed_start + len(rows[key]):
            raise ValueError('missing or duplicate native sample')
        rows[key].append(row['events'])
    if any(len(series) != args.count for series in rows.values()):
        raise ValueError('wrong sample count')
    return f'(slope -6 6 {body})', rows


def plan_for(context, pattern, method, direction):
    names = context.split(',')
    chords = [CHORDS[name][0] for name in names]
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': REGISTER, 'bass': (36, 43)})
    plan = plan.progression([(2, symbol) for symbol in chords], functional=False)
    plan = plan.line('bass', [Note(CHORDS[name][1], 2) for name in names])
    notes = [(token[0], Fraction(4, int(token[1:]))) for token in pattern.split()]
    if method == 'approach':
        body = ' '.join(f'{role}({d})' for role, d in notes)
        grammar = Grammar.bar(4, [(1, body)], direction=direction, distance=(1,))
        return plan.phrase('lead', 'A', grammar)
    i = next(i for i, (role, _) in enumerate(notes) if role == 'X')
    return enclose(plan, 'lead', 'A', prefix=notes[:i], suffix=notes[i + 3:],
                   durations=[d for _, d in notes[i:i + 3]], direction=direction, method=method)


def melody(score):
    events = []
    for event in score['voices'][0]:
        slots = 120 * Fraction(*event['duration'])
        if slots.denominator != 1:
            raise ValueError('off-grid duration')
        events.append([midi(event), int(slots)])
    return events


def inspect(context, pattern, events):
    names = context.split(',')
    tokens = pattern.split()
    if len(events) != len(tokens):
        return 'count'
    start = 0
    for token, (key, duration) in zip(tokens, events, strict=True):
        if type(duration) is not int or duration != 480 // int(token[1:]):
            return 'duration'
        if (key is None) != (token[0] == 'R'):
            return 'rest'
        if key is not None and (type(key) is not int or not REGISTER[0] <= key <= REGISTER[1]):
            return 'register'
        if token[0] == 'C' and key % 12 not in TONES[names[start // 240]]:
            return 'chord'
        start += duration
    index = tokens.index('A8')
    first, second, target = [events[i][0] for i in (index - 1, index, index + 1)]
    if abs(target - second) != 1:
        return 'unresolved'
    if first - target != target - second:
        return 'single'
    return 'up' if target > second else 'down'


def compose(context, pattern, method, seed, *, timings_ns=None):
    started = perf_counter_ns()
    direction = 1 if seed % 2 == 0 else -1
    plan = plan_for(context, pattern, method, direction)
    modeled = perf_counter_ns()
    result = solve(plan, seed=seed, max_solutions=1, timeout_ms=3000, trace_memory=False)
    solved = perf_counter_ns()
    if not result.feasible:
        raise ValueError((context, method, seed, result.record['stop']))
    candidate = result.candidates[0]
    harmony = [CHORDS[name][0] for name in context.split(',')]
    if candidate.harmony != harmony or verify_plan(plan, candidate.score, harmony)['status'] != 'passed':
        raise ValueError('plan failed')
    events = melody(candidate.score)
    status = inspect(context, pattern, events)
    target = pattern.split().index('A8') + 1
    if (events[target][0] - events[target - 1][0] != direction or
            status not in (('single', 'up', 'down') if method == 'approach' else ('up', 'down'))):
        raise ValueError((context, method, seed, events, status))
    if timings_ns is not None:
        timings_ns.update(model=modeled - started, solve=solved - modeled, verify=perf_counter_ns() - solved)
    return dict(seed=seed, direction=direction, score=candidate.score, harmony=harmony, events=events)


def summarize(context, pattern, lines):
    counts = Counter(inspect(context, pattern, line) for line in lines)
    both = counts['up'] + counts['down']
    return dict(total=counts.total(), resolved=both + counts['single'], enclosed=both, outcomes=counts)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--javac')
    parser.add_argument('--random-mode', choices=SEED_SCOPE, default='native')
    parser.add_argument('--seed-start', type=int, default=0)
    parser.add_argument('--count', type=int, default=30)
    args = parser.parse_args()
    if args.count < 1 or args.seed_start < 0 or args.seed_start + args.count > 2**63:
        parser.error('expected a positive count and nonnegative Java long seeds')
    args.javac = args.javac or str(Path(args.java).with_name('javac'))
    args.output.mkdir()
    compile_driver(args)
    digest = hashlib.sha256((args.root / 'src/imp/lickgen/LickGen.java').read_bytes()).hexdigest()
    summary = dict(count_per_context=args.count, seed_start=args.seed_start, register=REGISTER, slots_per_beat=120, chord_slots=240,
                   random_mode=args.random_mode, seed_scope=SEED_SCOPE[args.random_mode],
                   lickgen_sha256=digest, patterns=PATTERNS, native_patterns={}, stats={})
    for name, pattern in PATTERNS.items():
        stats = {}
        for method in ('wide', 'narrow', 'approach', 'phrase', 'propose'):
            if method in ('wide', 'narrow'):
                body, records = native(args, pattern, method == 'narrow')
                summary['native_patterns'][f'{name}-{method}'] = body
                lines = records
            else:
                records = {key: [compose(key, pattern, method, seed) for seed in range(args.seed_start, args.seed_start + args.count)]
                           for key in CONTEXTS}
                lines = {key: [row['events'] for row in rows] for key, rows in records.items()}
            (args.output / f'{name}-{method}.json').write_text(json.dumps(records), encoding='utf-8')
            stats[method] = {key: summarize(key, pattern, rows) for key, rows in lines.items()}
            print(name, method, {k: sum(row[k] for row in stats[method].values())
                                 for k in ('total', 'resolved', 'enclosed')}, flush=True)
        summary['stats'][name] = stats
    (args.output / 'summary.json').write_text(json.dumps(summary, indent=2), encoding='utf-8')


if __name__ == '__main__':
    main()
