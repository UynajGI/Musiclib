import argparse
from copy import deepcopy
from fractions import Fraction

from Services.Composer import (Chord, Note, Plan, bass_on_root, chord_tone_on_downbeat,
                               current, read_project, recheck, reopen, solve, verify,
                               verify_plan, write_project)


CHORUS = (67, 69, 71, 72, 74, 72)
WORDS = '让风带我回家'
VOICE = dict(family='voice', program=53, range=[60, 79], written_shift=0, polyphony=1,
             hand_span=None, breath_seconds=None, techniques=['ordinary'], dynamics=[1, 127],
             unmodeled=['breath', 'diction'])
PARTS = {'vocal': (60, 79), 'guitar': (48, 59), 'bass': (36, 47), 'drums': (35, 81)}


def harmonize(plan, bridge):
    chords = ('I', 'IV', 'V', 'I', *bridge, 'V', 'I')
    return plan.progression([(4, symbol) for symbol in chords], cadence='perfectAuthentic')


def composition(chorus, words, tempo):
    plan = Plan.form(key='C major', meter=(4, 4), lengths={'verse': 2, 'chorus': 2, 'bridge': 2},
                     order=['verse', 'chorus', 'bridge', 'chorus'], returns=['vocal'], parts=PARTS)
    plan = harmonize(plan.tempo(tempo), ('VI', 'IV'))
    refrain = (chorus, words, (1, 1, 2, 1, 1, 2), [1, 2, 1, 3])
    phrases = {'verse': ((64, 67, 64, 65, 67, 69), '晚霞落在河岸', (1, 1, 2, 1, 1, 2), [1, 3]),
               'chorus': refrain, 'chorus.2': refrain,
               'bridge': ((64, 60, 65, 69), '灯火渐近', (2, 2, 2, 2), [1, 3])}
    melody, lyrics = [], []
    for section, _ in plan.data['sections']:
        notes, text, durations, pattern = phrases[section]
        beat, _ = plan.span(section)
        for pitch, syllable, duration in zip(notes, text, durations, strict=True):
            lyrics.append((beat, syllable))
            melody.append(Note(pitch, duration))
            beat += duration
        plan = plan.texture('vocal', section, 'melody').texture('bass', section, 'bass')
        plan = plan.texture('guitar', section, 'accompaniment', pattern=pattern)
    plan = plan.line('vocal', melody).lyrics('vocal', lyrics).lock('vocal', ['pitch', 'onset', 'duration', 'rest'])
    plan = plan.accompany('bass', 'bass', pattern=[1, 1]).accompany('drums', 'drums', pattern=[36, 38, 36, 38])
    plan = plan.require(bass_on_root()).require(chord_tone_on_downbeat('vocal'))
    return plan.ensemble({'vocal': 'singer', 'guitar': 'guitar', 'bass': 'bass', 'drums': 'drums'},
                         registry={'singer': VOICE})


def replace_bridge(selected, bridge):
    span = selected.result.plan.span('bridge')
    edit = selected.reopen(part='bass', beats=span, fields=['pitch', 'harmony'])
    edit = reopen(edit, part='guitar', beats=span, fields=['rhythm'])
    return harmonize(edit, bridge).texture('guitar', 'bridge', 'accompaniment', pattern=[2, 1, 3, 2])


def timeline(line):
    beat = Fraction(0)
    events = {}
    for event in line:
        events[beat] = event
        beat += Fraction(*event['duration'])
    if beat != 32:
        raise ValueError('expected eight full bars')
    return events


def concert(event):
    pitch = event['pitch']
    if pitch is None:
        raise ValueError(f"unexpected rest at {event['id']}")
    natural = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
    return 12 * (pitch['octave'] + 1) + natural[pitch['letter']] + pitch['alter']


def check_score(version):
    score, spec = version['score'], version['spec']
    frozen = spec['generator']
    plan, harmony = Plan.restore(frozen['plan']), frozen['harmony']
    lines = dict(zip(plan.data['names'], map(timeline, score['voices']), strict=True))
    for part, instrument in zip(lines, spec['instruments'], strict=True):
        lo, hi = PARTS[part]
        expected = 'singer' if part == 'vocal' else part
        if instrument['name'] != expected or instrument['drums'] != (part == 'drums'):
            raise ValueError(f'wrong instrument for {part}')
        if not all(lo <= concert(event) <= hi for event in lines[part].values()):
            raise ValueError(f'out of range: {part}')
    for bar, symbol in enumerate(harmony):
        chord = Chord(symbol).tones('C major')
        for beat in (4 * bar, 4 * bar + 2):
            vocal, guitar, bass, drum = (concert(lines[p][beat]) for p in PARTS)
            if drum != 36 or bass % 12 != chord[0] or guitar % 12 not in chord or vocal % 12 not in chord:
                raise ValueError(f'wrong accent at beat {beat}')
            if concert(lines['drums'][beat + 1]) != 38:
                raise ValueError(f'wrong backbeat at beat {beat + 1}')
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed' or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid score: {report['violations']}")
    if plan.data['edit'] and recheck(plan, score, harmony)['report'] != report:
        raise ValueError('incremental and full checks disagree')
    return lines


def check_project(project):
    parent, child = project['versions']
    before, after = map(check_score, (parent, child))
    source, target = (v['spec']['generator'] for v in (parent, child))
    start, end = Plan.restore(source['plan']).span('bridge')
    if child['parent'] != parent['version_id'] or target['plan']['edit']['parent'] != source['identity']:
        raise ValueError('wrong parent')
    if source['plan']['lyrics'] != target['plan']['lyrics'] or before['vocal'] != after['vocal']:
        raise ValueError('changed vocal line or lyrics')
    chords = zip(source['harmony'], target['harmony'], strict=True)
    if [i for i, (old, new) in enumerate(chords) if old != new] != [4, 5]:
        raise ValueError('expected two reharmonized bridge bars')
    for part in PARTS:
        old, new = before[part], after[part]
        changes = {t for t in old.keys() | new.keys() if old.get(t) != new.get(t)}
        if bool(changes) != (part in ('bass', 'guitar')) or any(not start <= t < end for t in changes):
            raise ValueError(f'unexpected edits to {part}')


def choose(plan, seed):
    result = solve(plan, seed=seed, max_solutions=1)
    if not result.feasible:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    return result.select(result.candidates[0])


def run(seed, *, chorus=CHORUS, words=WORDS, tempo=96, bridge=('I', 'II')):
    selected = choose(composition(chorus, words, tempo), seed)
    project = selected.commit()
    original = deepcopy(current(project))
    choose(replace_bridge(selected, bridge), seed).commit(project)
    if project['versions'][0] != original:
        raise ValueError('parent mutated')
    check_project(project)
    return project


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path')
    parser.add_argument('--chorus', type=int, nargs=6, default=CHORUS)
    parser.add_argument('--words', default=WORDS)
    parser.add_argument('--tempo', type=int, default=96)
    parser.add_argument('--bridge', nargs=2, default=('I', 'II'))
    args = parser.parse_args()
    try:
        project = run(args.seed, chorus=args.chorus, words=args.words, tempo=args.tempo, bridge=args.bridge)
        write_project(project, args.path)
        check_project(read_project(args.path))
    except ValueError as error:
        parser.error(str(error))
