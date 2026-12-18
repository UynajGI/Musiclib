import argparse
from copy import deepcopy
from fractions import Fraction

from Services.Composer import (Chord, Grammar, Note, Plan, current, read_project, recheck, solve,
                               verify, verify_plan, weighted_accompaniment, write_project)


HARMONY = ('II7', 'V7', 'I7')
PARTS = {'lead': (64, 79), 'piano': (52, 63), 'bass': (36, 51)}
LOCK = ['duration', 'onset', 'pitch', 'rest']
PATTERNS = ((2, 4), (2, 0, 0, 4, 2, 0, 0, 4))
WEIGHTS = (3, 1)


def composition(seed, melody_weights, piano_weights, bass):
    plan = Plan(key='C major', meter=(4, 4), sections=[(s, 1) for s in HARMONY], parts=PARTS)
    plan = plan.progression([(4, s) for s in HARMONY])
    approach, plain = melody_weights
    grammar = Grammar.bar(4, [(approach, 'C(1) A(1) C(2)'), (plain, 'C(2) C(2)')],
                          version='approach-1', distance=(1,))
    for section in HARMONY:
        plan = plan.phrase('lead', section, grammar)
    options = zip(piano_weights, PATTERNS, strict=True)
    accompanied, record = weighted_accompaniment(plan, 'piano', 'chord', options, seed=seed)
    if bass is None:
        return accompanied.accompany('bass', 'bass', pattern=[1])
    # Section textures keep the sampled bars individually editable.
    for section, choice in zip(HARMONY, record['choices'], strict=True):
        plan = plan.texture('piano', section, 'accompaniment', pattern=PATTERNS[choice['index']])
    return plan.line('bass', [Note(key, 4) for key in bass]).lock('bass', LOCK)


def choose(plan, seed, count):
    result = solve(plan, seed=seed, max_solutions=count)
    if len(result.candidates) < count:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    lines = set()
    for candidate in result.candidates:
        if candidate.harmony != list(HARMONY) or verify_plan(plan, candidate.score, candidate.harmony)['status'] != 'passed':
            raise ValueError('invalid candidate')
        lines.add(tuple((midi(e), tuple(e['duration'])) for e in candidate.score['voices'][0]))
    if len(lines) != count:
        raise ValueError('expected distinct melodies')
    return result.select(result.candidates[0])


def midi(event):
    pitch = event['pitch']
    if pitch is None:
        return None
    natural = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
    return 12 * (pitch['octave'] + 1) + natural[pitch['letter']] + pitch['alter']


def bars(line):
    groups = [[] for _ in HARMONY]
    beat = Fraction(0)
    for event in line:
        index = beat // 4
        beat += Fraction(*event['duration'])
        if beat > 4 * (index + 1) or index >= len(groups):
            raise ValueError('unexpected bar boundary')
        groups[index].append(event)
    if beat != 12:
        raise ValueError('expected three complete bars')
    return groups


def check_score(version):
    score, spec = version['score'], version['spec']
    frozen = spec['generator']
    plan = Plan.restore(frozen['plan'])
    if frozen['harmony'] != list(HARMONY) or plan.data['locks'] != {'bass': LOCK}:
        raise ValueError('changed harmony or locks')
    report = verify_plan(plan, score, frozen['harmony'])
    if report['status'] != 'passed' or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid jazz score: {report['violations']}")
    if plan.data['edit'] and recheck(plan, score, frozen['harmony'])['report'] != report:
        raise ValueError('incremental and full checks disagree')
    lead, piano, bass = map(bars, score['voices'])
    for symbol, melody, comp, low in zip(HARMONY, lead, piano, bass, strict=True):
        chord = Chord(symbol).tones('C major')
        if len(low) != 1 or midi(low[0]) % 12 != chord[0]:
            raise ValueError('expected one bass root per bar')
        if any(midi(e) % 12 not in chord for e in comp if e['pitch']):
            raise ValueError('non-chord accompaniment')
        notes = list(map(midi, melody))
        if notes[0] % 12 not in chord or notes[-1] % 12 not in chord:
            raise ValueError('expected chord-tone endpoints')
        for note, target in zip(notes, notes[1:]):
            if note % 12 not in chord and (abs(target - note) != 1 or target % 12 not in chord):
                raise ValueError('unresolved approach')
    return lead, piano, bass


def check_project(project):
    first, second, third = project['versions']
    before = check_score(first)
    for parent, child, part in ((first, second, 0), (second, third, 1)):
        source, target = (v['spec']['generator'] for v in (parent, child))
        edit = target['plan']['edit']
        if child['parent'] != parent['version_id'] or edit['parent'] != source['identity'] or edit['score'] != parent['score']:
            raise ValueError('changed parent')
        after = check_score(child)
        changes = {(voice, bar) for voice in range(3) for bar in range(3)
                   if before[voice][bar] != after[voice][bar]}
        if changes != {(part, 1)}:
            raise ValueError(f'unexpected changes: {changes}')
        before = after


def run(seed, *, bass=None, melody_weights=WEIGHTS, piano_weights=WEIGHTS, direction=-1):
    generated = choose(composition(seed, melody_weights, piano_weights, None), seed, 2)
    if bass is None:
        bass = tuple(map(midi, generated.candidate.score['voices'][2]))
    plan = composition(seed, melody_weights, piano_weights, bass)
    selected = choose(plan, seed, 1)
    project = selected.commit()
    original = deepcopy(current(project))
    span = plan.span('V7')
    melody = selected.reopen(part='lead', beats=span, fields=['rhythm'])
    grammar = Grammar.bar(4, [(1, 'C(1) C(1/2) A(1/2) C(2)')], version='eighths-1',
                          direction=direction, distance=(1,))
    solo = choose(melody.phrase('lead', 'V7', grammar), seed, 1)
    solo.commit(project)
    piano = solo.reopen(part='piano', beats=span, fields=['rhythm'])
    old = bars(solo.candidate.score['voices'][1])[1]
    pattern = next(p for p in PATTERNS if len(p) != len(old))
    choose(piano.texture('piano', 'V7', 'accompaniment', pattern=pattern), seed, 1).commit(project)
    if project['versions'][0] != original:
        raise ValueError('parent mutated')
    check_project(project)
    return project


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path')
    parser.add_argument('--bass', type=int, nargs=3, metavar=('D', 'G', 'C'))
    parser.add_argument('--melody-weights', type=int, nargs=2, default=WEIGHTS, metavar=('APPROACH', 'PLAIN'))
    parser.add_argument('--piano-weights', type=int, nargs=2, default=WEIGHTS, metavar=('HALVES', 'SYNCOPATED'))
    parser.add_argument('--direction', type=int, choices=(-1, 1), default=-1)
    args = parser.parse_args()
    try:
        project = run(args.seed, bass=args.bass, melody_weights=args.melody_weights,
                      piano_weights=args.piano_weights, direction=args.direction)
        write_project(project, args.path)
        check_project(read_project(args.path))
    except ValueError as error:
        parser.error(str(error))
