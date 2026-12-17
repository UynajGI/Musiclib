import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Services.Composer import Grammar, Note, Plan, solve, verify_plan


REGISTER = (47, 82)
CONTEXTS = {'C,C': ['I', 'I'], 'C,Dm': ['I', 'ii']}
TONES = {'C': (0, 4, 7), 'Dm': (2, 5, 9)}
PATTERN = [('C', 4), ('R', 8), ('A', 8), ('C', 4), ('A', 8), ('C', 8)]
RHYTHM = ' '.join(f'{role}{d}' for role, d in PATTERN)


def native(args):
    driver = Path(__file__).resolve().with_name('LickPeer.java')
    with TemporaryDirectory() as home:
        command = [args.java, '-Djava.awt.headless=true', '-Duser.home=' + home, '--class-path',
                   args.classpath, str(driver), str(args.root.resolve()), str(args.count),
                   *map(str, REGISTER), RHYTHM, *CONTEXTS]
        result = subprocess.run(command, capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise RuntimeError(result.stderr[-1500:])
    samples = {key: [] for key in CONTEXTS}
    for line in result.stdout.splitlines():
        if not line.startswith('sample='):
            continue
        key, index, events = line[7:].split(' ', 2)
        if int(index) != len(samples[key]):
            raise ValueError('missing or duplicate native trial ' + line)
        samples[key].append(json.loads(events))
    if any(len(rows) != args.count for rows in samples.values()):
        raise ValueError('wrong native sample count')
    return samples


def compose(context, method, seed):
    symbols = CONTEXTS[context]
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': REGISTER, 'bass': (36, 38)})
    plan = plan.progression([(2, s) for s in symbols], functional=False)
    plan = plan.line('bass', [Note(36 + TONES[chord][0], 2) for chord in context.split(',')])
    body = ' '.join(f'{role}({Fraction(4, d)})' for role, d in PATTERN)
    direction = 1 if seed % 2 == 0 else -1
    grammar = Grammar.bar(4, [(1, body)], direction=direction, distance=(1,))
    if method == 'phrase':
        plan = plan.phrase('lead', 'A', grammar)
    else:
        plan = plan.propose('lead', grammar, hard=True)
    result = solve(plan, seed=seed, max_solutions=1, timeout_ms=3000)
    if not result.feasible:
        raise ValueError((context, method, seed, result.record['status'], result.record['stop']))
    candidate = result.candidates[0]
    if candidate.harmony != symbols or verify_plan(plan, candidate.score, symbols)['status'] != 'passed':
        raise ValueError(('inconsistent realization', context, method, seed, candidate.harmony))
    return dict(seed=seed, direction=direction, score=candidate.score, harmony=candidate.harmony)


def melody(score):
    lead, _ = score['voices']
    events = []
    for event in lead:
        pitch = event['pitch']
        midi = None
        if pitch is not None:
            pc = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[pitch['letter']]
            midi = 12 * (pitch['octave'] + 1) + pc + pitch['alter']
        events.append((midi, 120 * Fraction(*event['duration'])))
    return events


def check(context, events, direction):
    chords = context.split(',')
    onset = 0
    steps = []
    for i, ((role, d), (pitch, slots)) in enumerate(zip(PATTERN, events, strict=True)):
        if slots != 480 // d or (pitch is None) != (role == 'R'):
            raise ValueError(('duration or rest', i, events))
        if pitch is not None and (type(pitch) != int or not REGISTER[0] <= pitch <= REGISTER[1]):
            raise ValueError(('pitch out of range', i, pitch))
        if role == 'C' and pitch % 12 not in TONES[chords[onset // 240]]:
            raise ValueError(('wrong chord tone', context, onset, pitch))
        if role == 'A':
            target = events[i + 1][0]
            if target is None or abs(target - pitch) != 1 or direction is not None and target - pitch != direction:
                raise ValueError(('unresolved approach', onset, pitch, target))
            steps.append(target - pitch)
        onset += slots
    return steps


def measure(context, samples):
    targets = Counter()
    boundary = Counter()
    internal = Counter()
    for events, direction in samples:
        first, second = check(context, events, direction)
        boundary[first] += 1
        internal[second] += 1
        targets[events[3][0] % 12] += 1
    return dict(samples=targets.total(), beat3_pitch_classes=targets,
                boundary_semitones=boundary, internal_semitones=internal)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path, help='Impro-Visor checkout')
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--count', type=int, default=32, help='samples per method and chord progression')
    args = parser.parse_args()
    if args.count < 1:
        parser.error('positive sample count required')
    args.output.mkdir()
    foreign = native(args)
    (args.output / 'native.json').write_text(json.dumps(foreign), encoding='utf-8')
    summary = dict(rhythm=RHYTHM, slots_per_beat=120, chord_beats=2, register=REGISTER, contexts=CONTEXTS,
                   scope=['原生 LickGen 仅测 slope -6 6，固定 C、R、A 角色，未做后处理。',
                          'Composer 固定根音低声部满足转位要求，只比较旋律。',
                          '原生独立随机选音，Composer 按种子交替指定上下行。比较半音解决与和弦归属，方向和音级频数仅作描述。',
                          '未覆盖双向包围音、文法采样、风格与逐音随机结果一致性。'], results={})
    for context, rows in foreign.items():
        stats = {'native': measure(context, ((row, None) for row in rows))}
        for method in ('phrase', 'propose'):
            records = [compose(context, method, i) for i in range(args.count)]
            path = args.output / f'{method}-{context}.json'
            path.write_text(json.dumps(records), encoding='utf-8')
            stats[method] = measure(context, ((melody(r['score']), r['direction']) for r in records))
        summary['results'][context] = stats
        print(context, json.dumps(stats))
    (args.output / 'summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')


if __name__ == '__main__':
    main()
