import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import re
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from Services.Composer import Plan, solve, verify_plan, weighted_accompaniment
from Services.Composer.weighted_accompaniment import styled_accompaniment


PPQ = 480
BAR = 4 * PPQ
CONTEXTS = {
    'C': dict(key='C major', chords=('Dm7', 'G7', 'CM7'), symbols=['ii7', 'V7', 'I7'],
              tones=[(2, 5, 9, 0), (7, 11, 2, 5), (0, 4, 7, 11)]),
    'G': dict(key='G major', chords=('Am7', 'D7', 'GM7'), symbols=['ii7', 'V7', 'I7'],
              tones=[(9, 0, 4, 7), (2, 6, 9, 0), (7, 11, 2, 6)]),
}
PATTERNS = {'bass': [1, 1, 1, 1], 'chords': [1, 0, 1, 0], 'drums': [0, 51, 42, 51]}


def native(args, context):
    with TemporaryDirectory() as home:
        driver = Path(__file__).resolve().with_name('StylePeer.java')
        command = [args.java, '-Djava.awt.headless=true', '-Duser.home=' + home, '--class-path',
                   args.classpath, str(driver), str(args.root.resolve()), str(args.count),
                   str(args.style_file.resolve()) if args.style_file else '-', *context['chords']]
        result = subprocess.run(command, capture_output=True, text=True, timeout=180)
        (args.output / 'native-process.json').write_text(
            json.dumps(dict(returncode=result.returncode, stdout=result.stdout, stderr=result.stderr,
                            requested_samples=args.count)), encoding='utf-8')
        if result.returncode:
            raise RuntimeError(result.stderr[-1500:])
    samples = []
    for line in result.stdout.splitlines():
        if not line.startswith('sample='):
            continue
        index, end, events = line[7:].split(' ', 2)
        if int(index) != len(samples) or int(end) != BAR * len(context['chords']):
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


def base_plan(context, *, styled=False):
    percussion = {'ride': (35, 81), 'comp': (35, 81)} if styled else {'drums': (35, 81)}
    parts = {'bass': (31, 47), **{name: (45, 69) for name in VOICES}, **percussion}
    plan = Plan(key=context['key'], meter=(4, 4), sections=[('A', len(context['chords']))], parts=parts)
    return plan.progression([(4, s) for s in context['symbols']], functional=False)


def accompaniment(context):
    plan = base_plan(context).accompany('bass', 'bass', pattern=PATTERNS['bass'])
    plan = plan.accompany(VOICES, 'chord', pattern=PATTERNS['chords'])
    return plan.accompany('drums', 'drums', pattern=PATTERNS['drums'])


def sampled(seed, sampling_unit, context):
    plan = base_plan(context)
    draws = {}
    for i, (style, alternatives) in enumerate(ALTERNATIVES.items()):
        voices = VOICES if style == 'chord' else style
        plan, draws[style] = weighted_accompaniment(plan, voices, style, alternatives,
                                                   seed=seed * len(ALTERNATIVES) + i, sampling_unit=sampling_unit)
    return dict(compose(plan, seed, context), draws=draws, plan=plan.data)


def styled(seed, style, context):
    plan, draws = styled_accompaniment(base_plan(context, styled=True), 'bass', VOICES,
                                       ['ride', 'comp'], style=style, seed=seed)
    return dict(seed=seed, draws=draws, plan=plan.data)


def compose(plan, seed, context):
    result = solve(plan, seed=seed, max_solutions=1, timeout_ms=5000)
    if not result.feasible:
        raise ValueError((seed, result.record['status'], result.record['stop']))
    candidate = result.candidates[0]
    if candidate.harmony != context['symbols'] or verify_plan(plan, candidate.score, candidate.harmony)['status'] != 'passed':
        raise ValueError(('unverified accompaniment', seed, candidate.harmony))
    events = []
    for name, voice in zip(plan.data['names'], candidate.score['voices'], strict=True):
        part = name if name == 'bass' else 'drums' if name in ('drums', 'ride', 'comp') else 'chords'
        tick = 0
        for event in voice:
            pitch = event['pitch']
            duration = PPQ * Fraction(*event['duration'])
            if duration.denominator != 1:
                raise ValueError('duration outside the MIDI grid')
            if pitch is not None:
                pc = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[pitch['letter']]
                events.append([part, tick, 12 * (1 + pitch['octave']) + pc + pitch['alter'],
                               int(duration), event.get('velocity')])
            tick += int(duration)
        if tick != BAR * len(context['chords']):
            raise ValueError(('wrong score duration', name, tick))
    return dict(seed=seed, score=candidate.score, harmony=candidate.harmony, events=events)


def measure(rows, context):
    stats = {p: dict(notes=0, onsets=0, onsets_per_bar=Counter(), onset_ticks_in_bar=Counter(),
                     duration_ticks=Counter(), velocities=Counter(), unspecified_velocity=0) for p in PATTERNS}
    stats['bass'].update(root_downbeats=0, chord_tones=0, downbeats=0, missing_downbeats=0)
    stats['chords'].update(chord_tones=0)
    stats['drums'].update(keys=Counter())
    for row in rows:
        attacks = {p: set() for p in PATTERNS}
        for part, tick, pitch, duration, velocity in row:
            if part not in attacks or type(tick) is not int or not 0 <= tick < BAR * len(context['chords']):
                raise ValueError(('invalid track or tick', part, tick))
            if type(pitch) is not int or not 0 <= pitch <= 127:
                raise ValueError(('invalid MIDI note', pitch))
            bar, offset = divmod(tick, BAR)
            track = stats[part]
            track['notes'] += 1
            if type(duration) is not int or duration <= 0:
                raise ValueError(('invalid note duration', duration))
            if velocity is not None and (type(velocity) is not int or not 1 <= velocity <= 127):
                raise ValueError(('invalid velocity', velocity))
            track['duration_ticks'][duration] += 1
            if velocity is None:
                track['unspecified_velocity'] += 1
            else:
                track['velocities'][velocity] += 1
            if part == 'drums':
                track['keys'][pitch] += 1
            else:
                track['chord_tones'] += pitch % 12 in context['tones'][bar]
            if part == 'bass' and not offset:
                track['downbeats'] += 1
                track['root_downbeats'] += pitch % 12 == context['tones'][bar][0]
            attacks[part].add(tick)
        for part, ticks in attacks.items():
            if not ticks:
                raise ValueError(('missing track', part))
            if part == 'bass':
                stats[part]['missing_downbeats'] += sum(i * BAR not in ticks for i in range(len(context['chords'])))
            stats[part]['onsets'] += len(ticks)
            stats[part]['onset_ticks_in_bar'].update(t % BAR for t in ticks)
            bars = Counter(t // BAR for t in ticks)
            stats[part]['onsets_per_bar'].update(bars[i] for i in range(len(context['chords'])))
    return stats


def weight_report(source, records):
    native_weights = {}
    for part in ('bass', 'chord', 'drum'):
        values = []
        for match in re.finditer(r'\(' + part + r'-pattern\b', source):
            depth = 0
            for end in range(match.start(), len(source)):
                depth += (source[end] == '(') - (source[end] == ')')
                if depth == 0:
                    value, = re.findall(r'\(weight\s+([^()\s]+)\)', source[match.start():end + 1])
                    values.append(value)
                    break
        native_weights[part] = values
    ours = {}
    for part, alternatives in ALTERNATIVES.items():
        choices = Counter()
        for record in records:
            draw = record['draws'][part]
            if draw['weights'] != [weight for weight, _ in alternatives]:
                raise ValueError(('inconsistent accompaniment weights', part))
            for choice in draw['choices']:
                index = choice['index']
                if not 0 <= index < len(alternatives):
                    raise ValueError(('invalid pattern choice', part, index))
                lower = sum(weight for weight, _ in alternatives[:index])
                if not lower <= choice['draw'] < lower + alternatives[index][0]:
                    raise ValueError(('choice outside weight interval', part, choice))
                choices[index] += 1
        ours[part] = dict(weights=[weight for weight, _ in alternatives], observed_choices=dict(choices))
    return dict(native=native_weights, musiclib=ours,
                scope='Native configured weights and Composer per-draw indices retained. Native internal choice indices unavailable. '
                      'Composer patterns and weights remain manually configured across both native styles.')


def measure_styled(records, context):
    stats = {part: dict(notes=0, onsets=0, onsets_per_bar=Counter(), onset_ticks_in_bar=Counter(),
                        duration_ticks=Counter(), velocities=Counter(), unspecified_velocity=0) for part in PATTERNS}
    stats['bass'].update(root_downbeats=0, chord_tones=0, downbeats=0, missing_downbeats=0)
    stats['chords'].update(chord_tones=0)
    stats['drums'].update(keys=Counter())
    for record in records:
        attacks = {part: [set() for _ in context['chords']] for part in PATTERNS}
        for role, role_record in record['draws']['tracks'].items():
            part = 'bass' if role == 'bass' else 'chords' if role == 'chord' else 'drums'
            voices = role_record['voices']
            for choice in role_record['choices']:
                cells = role_record['cycle'][choice['phase']]['patterns'][choice['index']]
                offset = 0
                for value, fraction in cells:
                    duration = Fraction(*fraction) * PPQ
                    if duration.denominator != 1:
                        raise ValueError(('style duration outside MIDI grid', role, fraction))
                    ticks = int(duration)
                    if value:
                        for voice in voices:
                            stats[part]['notes'] += 1
                            stats[part]['duration_ticks'][ticks] += 1
                            stats[part]['unspecified_velocity'] += 1
                        attacks[part][choice['bar']].add(offset)
                        if part == 'bass':
                            bar = choice['bar']
                            stats[part]['chord_tones'] += 1
                            if offset == 0:
                                stats[part]['downbeats'] += 1
                                stats[part]['root_downbeats'] += value == 1
                        elif part == 'chords':
                            stats[part]['chord_tones'] += len(voices)
                        else:
                            stats[part]['keys'][value] += len(voices)
                    offset += ticks
                if offset != BAR:
                    raise ValueError(('style bar does not fill 4/4', role, offset))
        for part, bars in attacks.items():
            for bar, ticks in enumerate(bars):
                if part == 'bass' and 0 not in ticks:
                    stats[part]['missing_downbeats'] += 1
                stats[part]['onsets'] += len(ticks)
                stats[part]['onset_ticks_in_bar'].update(ticks)
                if ticks:
                    stats[part]['onsets_per_bar'][len(ticks)] += 1
    return stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path, help='Impro-Visor checkout')
    parser.add_argument('output', type=Path)
    parser.add_argument('--java', required=True)
    parser.add_argument('--classpath', required=True)
    parser.add_argument('--count', type=int, default=32)
    parser.add_argument('--sampling-unit', choices=('bar', 'harmony'), default='bar')
    parser.add_argument('--context', choices=tuple(CONTEXTS), default='C')
    parser.add_argument('--style-file', type=Path, help='native style S-expression, default is My.voc swing')
    parser.add_argument('--composer-style', choices=('swing', 'bossa'), help='add the reusable style-specific accompaniment comparison')
    parser.add_argument('--seed-start', type=int, default=0)
    args = parser.parse_args()
    if args.count < 1:
        parser.error('positive sample count required')
    args.output.mkdir()
    context = CONTEXTS[args.context]
    foreign = native(args, context)
    (args.output / 'native.json').write_text(json.dumps(foreign), encoding='utf-8')
    plan = accompaniment(context)
    records = [compose(plan, seed, context) for seed in range(args.count)]
    (args.output / 'musiclib.json').write_text(json.dumps(dict(plan=plan.data, records=records)), encoding='utf-8')
    weighted = [sampled(i, args.sampling_unit, context) for i in range(args.seed_start, args.seed_start + args.count)]
    (args.output / 'weighted.json').write_text(json.dumps(weighted), encoding='utf-8')
    styled_records = ([styled(seed, args.composer_style, context)
                       for seed in range(args.seed_start, args.seed_start + args.count)]
                      if args.composer_style else [])
    if args.composer_style:
        (args.output / 'styled.json').write_text(json.dumps(styled_records), encoding='utf-8')
    style_source = args.style_file if args.style_file else args.root / 'vocab/My.voc'
    source = style_source.read_text(encoding='utf-8')
    resources = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in
                 {'style': style_source, 'vocabulary': args.root / 'vocab/My.voc',
                  'preferences': args.root / 'vocab/My.prefs', 'driver': Path(__file__).with_name('StylePeer.java')}.items()}
    summary = dict(samples_per_engine=args.count, chords=context['chords'], symbols=context['symbols'],
                   pitch_classes=context['tones'], key=context['key'], style_name=re.findall(r'\(style\s*\(name\s+([^()]+)\)', source)[0],
                   resources=resources, ppq=PPQ, beats_per_bar=4, patterns=PATTERNS, native=measure(foreign, context),
                   musiclib=measure([r['events'] for r in records], context), alternatives=ALTERNATIVES,
                   weighted=measure([r['events'] for r in weighted], context), sampling_unit=args.sampling_unit,
                   weights=weight_report(source, weighted),
                   duration_scope='Native MIDI Note On/Off paired FIFO by track, channel and pitch, measured at 480 PPQ. '
                                  'Composer symbolic notated durations converted at 480 PPQ. Articulation and release shaping differ.',
                   velocity_scope='Native MIDI onset velocities counted. Composer explicit symbolic velocities counted, '
                                  'absent values recorded separately. No velocity or timbre matching configured.',
                   scope=['原生风格保持独立随机抽样。Composer 使用固定音型基线与人工带权音型，两组原生风格共享相同的 Composer 音型和权重。',
                          '按每轨同一时刻合并音头，时值与力度按逐音符记录分别统计。',
                          '和弦归属按发音时刻的七和弦四音统计，低音首拍根音、非和弦音与缺失首拍按实际计数保留。'])
    distances = {}
    for group in ('musiclib', 'weighted'):
        distances[group] = {}
        for part in PATTERNS:
            distances[group][part] = {}
            for metric in ('onsets_per_bar', 'onset_ticks_in_bar', 'duration_ticks'):
                a, b = summary['native'][part][metric], summary[group][part][metric]
                na, nb = sum(a.values()), sum(b.values())
                distance = sum(abs(a[k] / na - b[k] / nb) for k in a.keys() | b.keys()) / 2
                distances[group][part][metric] = distance
    summary['total_variation'] = distances
    if styled_records:
        styled_stats = measure_styled(styled_records, context)
        styled_distances = {}
        for part in PATTERNS:
            styled_distances[part] = {}
            for metric in ('onsets_per_bar', 'onset_ticks_in_bar', 'duration_ticks'):
                a, b = summary['native'][part][metric], styled_stats[part][metric]
                na, nb = sum(a.values()), sum(b.values())
                styled_distances[part][metric] = sum(abs(a[k] / na - b[k] / nb)
                                                      for k in a.keys() | b.keys()) / 2
        summary['styled'] = styled_stats
        summary['styled_details'] = [record['draws'] for record in styled_records]
        summary['styled_style'] = args.composer_style
        summary['styled_seed_range'] = [args.seed_start, args.seed_start + args.count]
        summary['styled_total_variation'] = styled_distances
    (args.output / 'summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding='utf-8')
    print(json.dumps({k: summary[k] for k in ('native', 'musiclib', 'weighted')}))


if __name__ == '__main__':
    main()
