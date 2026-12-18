import argparse
from fractions import Fraction
from random import Random

from Services.Composer import (Note, Plan, all_interval_rows, build_score, read_project,
                               recheck, search_sequence, solve, transform, verify,
                               verify_plan, write_project)


MODES = {'pentatonic-v1': {'do': 0, 're': 2, 'mi': 4, 'sol': 7, 'la': 9},
         'dorian-v1': {'do': 0, 're': 2, 'me': 3, 'fa': 5, 'sol': 7, 'la': 9, 'te': 10}}
CYCLES = {4: (1, Fraction(1, 2), Fraction(1, 2), 1, 1),
          3: (Fraction(1, 2), Fraction(1, 2), 1, 1)}


def modal_line(seed, mode, rhythm, opening):
    degrees = MODES[mode]
    rng = Random(seed)
    if len(opening) > len(rhythm):
        raise ValueError('opening exceeds one cycle')

    def choices(prefix):
        i = len(prefix) % len(rhythm)
        if i == 0:
            allowed = ['do']
        else:
            previous = degrees[prefix[-1]]
            direction = 1 if i <= 2 else -1
            allowed = [d for d, pc in degrees.items() if pc and 0 < direction * (pc - previous) <= 5]
        if len(prefix) < len(opening):
            return [opening[i]] if opening[i] in allowed else []
        rng.shuffle(allowed)
        return allowed

    result = search_sequence(3 * len(rhythm), choices)
    if result['witness'] is None:
        raise ValueError(f"modal opening: {result['status']}")
    return build_score([[dict(pitch=60 + degrees[d], duration=[t.numerator, t.denominator],
                              source=dict(mode=mode, degree=d))
                         for d, t in zip(result['witness'], rhythm * 3, strict=True)]])


def composition(seed, mode, cycle, opening, prefix):
    if len(prefix) > 12:
        raise ValueError('expected at most twelve pitch classes')
    pattern = list(prefix) + [None] * (12 - len(prefix)) if prefix else None
    result = all_interval_rows(pattern, max_solutions=2)
    if not result['rows']:
        raise ValueError(f"all-interval row: {result['stop']}")
    row = result['rows'][seed % len(result['rows'])]
    unit = Fraction(cycle, 12)
    prime = [Note(48 + pc, unit) for pc in row]
    plan = Plan(key='C major', meter=(cycle, 4), parts={'mode': (60, 71), 'series': (36, 59)},
                sections=[('prime', 1), ('variation', 1), ('retrograde', 1)])
    degrees = MODES[mode]
    melody = modal_line(seed, mode, CYCLES[cycle], opening)
    plan = plan.bind('mode', score=melody).mode('mode', degrees=degrees, ascending=list(degrees),
                                               descending=list(reversed(degrees)), cycle=cycle, landing='do')
    return plan.line('series', [*prime, *[Note(None, unit)] * 12, *transform(prime, reverse=True)])


def variation(plan, form):
    start, _ = plan.span('variation')
    return plan.develop('series', plan.span('prime'), at=start,
                        axis=48 if 'I' in form else None, reverse='R' in form)


def choose(plan, seed):
    result = solve(plan, seed=seed, max_solutions=1)
    if not result.feasible:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    return result.select(result.candidates[0])


def pitch(event):
    p = event['pitch']
    if p is None:
        raise ValueError('unexpected rest')
    return 12 * (p['octave'] + 1) + dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)[p['letter']] + p['alter']


def check_score(version):
    score, spec = version['score'], version['spec']
    frozen = spec['generator']
    plan, harmony = Plan.restore(frozen['plan']), frozen['harmony']
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed' or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid score: {report['violations']}")
    if plan.data['edit'] and recheck(plan, score, harmony)['report'] != report:
        raise ValueError('incremental and full checks disagree')
    melody, series = score['voices']
    cycle = Fraction(*plan.data['native']['cycle'])
    mode = melody[0]['source']['mode']
    if cycle.denominator != 1 or cycle.numerator not in CYCLES:
        raise ValueError('unknown rhythm cycle')
    if [Fraction(*event['duration']) for event in melody] != list(CYCLES[cycle.numerator]) * 3:
        raise ValueError('wrong rhythm cycle')
    if [Fraction(*r['onset']) for r in report['native'] if r['landing']] != [0, cycle, 2 * cycle]:
        raise ValueError('missing cycle landing')
    for event, step in zip(melody, report['native'], strict=True):
        if event['source']['mode'] != mode or pitch(event) != 60 + MODES[mode][step['degree']]:
            raise ValueError('wrong native degree')
    if len(series) != 36 or any(Fraction(*e['duration']) != cycle / 12 for e in series):
        raise ValueError('wrong series rhythm')
    keys = list(map(pitch, series))
    prime = keys[:12]
    if sorted(prime) != list(range(48, 60)) or sorted((b - a) % 12 for a, b in zip(prime, prime[1:])) != list(range(1, 12)):
        raise ValueError('expected an all-interval row')
    motive, = plan.data['motives']
    middle = [96 - n for n in prime] if motive['axis'] == 48 else prime
    if motive['reverse']:
        middle = middle[::-1]
    if keys[12:] != middle + prime[::-1]:
        raise ValueError('wrong row transformation')


def check_project(project):
    parent, child = project['versions']
    check_score(parent)
    check_score(child)
    before, after = (v['spec']['generator'] for v in (parent, child))
    edit = after['plan']['edit']
    if (child['parent'] != parent['version_id'] or edit['parent'] != before['identity']
            or edit['score'] != parent['score']):
        raise ValueError('wrong parent')
    melody, row = parent['score']['voices']
    fixed, changed = child['score']['voices']
    if melody != fixed or row[:12] != changed[:12] or row[24:] != changed[24:]:
        raise ValueError('changes outside variation')
    if list(map(pitch, row[12:24])) == list(map(pitch, changed[12:24])):
        raise ValueError('unchanged variation')


def run(seed, *, mode='pentatonic-v1', cycle=4, opening=(), prefix=(), form='RI'):
    base = composition(seed, mode, cycle, opening, prefix)
    selected = choose(variation(base, 'I'), seed)
    project = selected.commit()
    edit = selected.reopen(part='series', beats=base.span('variation'), fields=['pitch'])
    reopened = Plan.restore(dict(edit.data, motives=[]))
    choose(variation(reopened, form), seed).commit(project)
    check_project(project)
    return project


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path')
    parser.add_argument('--mode', choices=MODES, default='pentatonic-v1')
    parser.add_argument('--cycle', type=int, choices=CYCLES, default=4)
    parser.add_argument('--opening', nargs='+', default=())
    parser.add_argument('--prefix', type=int, nargs='+', default=())
    parser.add_argument('--form', choices=['RI', 'R', 'P'], default='RI')
    args = parser.parse_args()
    try:
        project = run(args.seed, mode=args.mode, cycle=args.cycle, opening=args.opening,
                      prefix=args.prefix, form=args.form)
        write_project(project, args.path)
        check_project(read_project(args.path))
    except ValueError as error:
        parser.error(str(error))
