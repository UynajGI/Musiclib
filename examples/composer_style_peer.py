import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Services.Composer import Plan, solve, verify_plan, weighted_accompaniment


PPQ = 480
BAR = 4 * PPQ
CHORDS = ('Dm7', 'G7', 'CM7')
SYMBOLS = ['ii7', 'V7', 'I7']
TONES = [(2, 5, 9, 0), (7, 11, 2, 5), (0, 4, 7, 11)]
PATTERNS = {'bass': [1, 1, 1, 1], 'chords': [1, 0, 1, 0], 'drums': [0, 51, 42, 51]}


def native(args):
    with TemporaryDirectory() as home:
        driver = Path(__file__).resolve().with_name('StylePeer.java')
        command = [args.java, '-Djava.awt.headless=true', '-Duser.home=' + home, '--class-path',
                   args.classpath, str(driver), str(args.root.resolve()), str(args.count), *CHORDS]
        result = subprocess.run(command, capture_output=True, text=True, timeout=180)
        if result.returncode:
            raise RuntimeError(result.stderr[-1500:])
    samples = []
    for line in result.stdout.splitlines():
        if not line.startswith('sample='):
            continue
        index, end, events = line[7:].split(' ', 2)
        if int(index) != len(samples) or int(end) != BAR * len(CHORDS):
            raise ValueError(('invalid native trial or duration', index, end))
        samples.append(json.loads(events))
    if len(samples) != args.count:
        raise ValueError('wrong native sample count')
    return samples


VOICES = ['root', 'third', 'fifth', 'seventh']
ALTERNATIVES = {
    'bass': [(3, [1, 1, 1, 1]), (1, [(1, 3), (1, 3), (1, 3), (1, 2), 1])],
    'chord': [(5, [1, 0, 0, 0]), (1, [0, 1, 0, 0]), (3, [1, 0, 1, 0]), (1, [1, 1, 1, 0])],
    'drums': [(1, [(51, 2), 51, (42, 3), (51, 3), (42, 3)]),
              (2, [(51, 3), (42, 2), 51, (51, 3), (42, 2), 51])],
}


def base_plan():
    parts = {'bass': (31, 47), **{name: (45, 69) for name in VOICES}, 'drums': (35, 81)}
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', len(CHORDS))], parts=parts)
    return plan.progression([(4, s) for s in SYMBOLS], functional=False)


def accompaniment():
    plan = base_plan().accompany('bass', 'bass', pattern=PATTERNS['bass'])
    plan = plan.accompany(VOICES, 'chord', pattern=PATTERNS['chords'])
    return plan.accompany('drums', 'drums', pattern=PATTERNS['drums'])


def sampled(seed, sampling_unit):
    plan = base_plan()
    draws = {}
    for i, (style, alternatives) in enumerate(ALTERNATIVES.items()):
        voices = VOICES if style == 'chord' else style
        plan, draws[style] = weighted_accompaniment(plan, voices, style, alternatives,
                                                   seed=seed * len(ALTERNATIVES) + i, sampling_unit=sampling_unit)
    return dict(compose(plan, seed), draws=draws, plan=plan.data)


def compose(plan, seed):
    result = solve(plan, seed=seed, max_solutions=1, timeout_ms=5000)
    if not result.feasible:
        raise ValueError((seed, result.record['status'], result.record['stop']))
    candidate = result.candidates[0]
    if candidate.harmony != SYMBOLS or verify_plan(plan, candidate.score, candidate.harmony)['status'] != 'passed':
        raise ValueError(('unverified accompaniment', seed, candidate.harmony))
    events = []
    for name, voice in zip(plan.data['names'], candidate.score['voices'], strict=True):
        part = name if name in ('bass', 'drums') else 'chords'
        tick = 0
        for event in voice:
            pitch = event['pitch']
            if pitch is not None:
                pc = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[pitch['letter']]
                events.append([part, tick, 12 * (1 + pitch['octave']) + pc + pitch['alter']])
            duration = PPQ * Fraction(*event['duration'])
            if duration.denominator != 1:
                raise ValueError('duration outside the MIDI grid')
            tick += int(duration)
        if tick != BAR * len(CHORDS):
            raise ValueError(('wrong score duration', name, tick))
    return dict(seed=seed, score=candidate.score, harmony=candidate.harmony, events=events)


def measure(rows):
    stats = {p: dict(notes=0, onsets=0, onsets_per_bar=Counter(), onset_ticks_in_bar=Counter()) for p in PATTERNS}
    stats['bass'].update(root_downbeats=0, chord_tones=0)
    stats['chords'].update(chord_tones=0)
    stats['drums'].update(keys=Counter())
    for row in rows:
        attacks = {p: set() for p in PATTERNS}
        for part, tick, pitch in row:
            if part not in attacks or type(tick) != int or not 0 <= tick < BAR * len(CHORDS):
                raise ValueError(('invalid track or tick', part, tick))
            if type(pitch) != int or not 0 <= pitch <= 127:
                raise ValueError(('invalid MIDI note', pitch))
            bar, offset = divmod(tick, BAR)
            track = stats[part]
            track['notes'] += 1
            if part == 'drums':
                track['keys'][pitch] += 1
            else:
                track['chord_tones'] += pitch % 12 in TONES[bar]
            if part == 'bass' and not offset:
                if pitch % 12 != TONES[bar][0] or tick in attacks[part]:
                    raise ValueError(('unexpected downbeat bass', bar, pitch))
                track['root_downbeats'] += 1
            attacks[part].add(tick)
        for part, ticks in attacks.items():
            if not ticks or part == 'bass' and not all(i * BAR in ticks for i in range(len(CHORDS))):
                raise ValueError(('missing track or downbeat', part))
            stats[part]['onsets'] += len(ticks)
            stats[part]['onset_ticks_in_bar'].update(t % BAR for t in ticks)
            bars = Counter(t // BAR for t in ticks)
            stats[part]['onsets_per_bar'].update(bars[i] for i in range(len(CHORDS)))
    return stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path, help='Impro-Visor checkout')
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--count', type=int, default=32)
    parser.add_argument('--sampling-unit', choices=('bar', 'harmony'), default='bar')
    args = parser.parse_args()
    if args.count < 1:
        parser.error('positive sample count required')
    args.output.mkdir()
    foreign = native(args)
    (args.output / 'native.json').write_text(json.dumps(foreign), encoding='utf-8')
    plan = accompaniment()
    records = [compose(plan, i) for i in range(args.count)]
    (args.output / 'musiclib.json').write_text(json.dumps(dict(plan=plan.data, records=records)), encoding='utf-8')
    weighted = [sampled(i, args.sampling_unit) for i in range(args.count)]
    (args.output / 'weighted.json').write_text(json.dumps(weighted), encoding='utf-8')
    summary = dict(samples_per_engine=args.count, chords=CHORDS, symbols=SYMBOLS, pitch_classes=TONES,
                   ppq=PPQ, beats_per_bar=4, patterns=PATTERNS, native=measure(foreign),
                   musiclib=measure([r['events'] for r in records]), alternatives=ALTERNATIVES,
                   weighted=measure([r['events'] for r in weighted]), sampling_unit=args.sampling_unit,
                   scope=['原生 My.voc 的 swing 随机选择伴奏型。Composer 保留固定 accompany 基线，另按人工设定的权重抽取音型。',
                          '固定组保留首拍休止，加权组的鼓轨在首拍发音。两组低音均使用和弦根音。',
                          '按每轨同一时刻合并音头。原生读取正力度 MIDI Note On，Composer 从验证后的乐谱换算时刻。',
                          '和弦归属按发音时刻的七和弦四音统计，未比较延伸音的功能、演奏时长、力度或音色。'])
    distances = {}
    for group in ('musiclib', 'weighted'):
        distances[group] = {}
        for part in PATTERNS:
            distances[group][part] = {}
            for metric in ('onsets_per_bar', 'onset_ticks_in_bar'):
                a, b = summary['native'][part][metric], summary[group][part][metric]
                na, nb = sum(a.values()), sum(b.values())
                distance = sum(abs(a[k] / na - b[k] / nb) for k in a.keys() | b.keys()) / 2
                distances[group][part][metric] = distance
    summary['total_variation'] = distances
    (args.output / 'summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps({k: summary[k] for k in ('native', 'musiclib', 'weighted')}))


if __name__ == '__main__':
    main()
