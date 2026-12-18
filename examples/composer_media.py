import argparse
from copy import deepcopy
from fractions import Fraction
import json

from Services.Composer import (Note, Plan, bass_on_root, current, in_scale, read_project,
                               recheck, reopen, solve, verify, verify_plan, write_project)


THEME = (60, 64, 67, 60)
FPS = 24
ORIGINAL_FRAME = 132
ORIGINAL_ROUTE = ('theme', 'explore', 'explore', 'action', 'theme.2')
ROUTE = ('theme', 'explore', 'action', 'action', 'theme.2')
EDGES = (('theme', 'explore'), ('explore', 'action'), ('action', 'theme.2'))
PARTS = {'lead': (60, 72), 'bass': (36, 47)}
ACTION_BPM = 120


def rhythms(plan, theme, action):
    plan = plan.rhythm_map('lead', [[[Note(pitch) for pitch in theme]], [[2, 1, 1]], action, [[1] * 4]])
    return plan.rhythm_map('bass', [[[2, 2]], [[2, 2]], action, [[2, 2]]])


def composition(seed, theme):
    plan = Plan.form(key='C major', meter=(4, 4), parts=PARTS,
                     lengths={'theme': 1, 'explore': 1, 'action': 1},
                     order=['theme', 'explore', 'action', 'theme'], returns=['lead'])
    plan = plan.tempo(96).perform(seed=seed, jitter_ms=12, tempi=[(8, ACTION_BPM)])
    plan = plan.require(in_scale('lead')).require(bass_on_root())
    plan = rhythms(plan, theme, [[1, 2, 1]])
    return plan.media(fps=FPS, cues=[(part, 9, ORIGINAL_FRAME, 0) for part in PARTS],
                      edges=(*EDGES, ('explore', 'explore')), path=ORIGINAL_ROUTE)


def redirect(selected, frame, route):
    plan = selected.result.plan
    span = plan.span('action')
    offset = (Fraction(frame, FPS) - span[0] * 60 / plan.data['bpm']) * ACTION_BPM / 60
    if not 0 < offset < 3 or frame == ORIGINAL_FRAME:
        raise ValueError('choose a new action frame between 121 and 155')
    edit = selected.reopen(part='lead', beats=span, fields=['rhythm'])
    edit = reopen(edit, part='bass', beats=span, fields=['rhythm'])
    edit = edit.media(fps=FPS, cues=[(part, span[0] + offset, frame, 0) for part in PARTS],
                      edges=(*EDGES, ('action', 'action'), ('action', 'explore')), path=route)
    if not route or route[0] != 'theme' or route[-1] != 'theme.2':
        raise ValueError('route must start and end with the theme')
    theme = [row['pitch'] for row in plan.data['rhythms']['lead']['by_bar'][0][0]]
    return rhythms(edit, theme, [[1, 2, 1], [offset, 3 - offset, 1]])


def choose(plan, seed):
    result = solve(plan, seed=seed, max_solutions=1)
    if not result.feasible:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    return result.select(result.candidates[0])


def check_score(version):
    score, spec = version['score'], version['spec']
    frozen = spec['generator']
    plan, harmony = Plan.restore(frozen['plan']), frozen['harmony']
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed' or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid score: {report['violations']}")
    if report != frozen['evidence'] or plan.data['edit'] and recheck(plan, score, harmony)['report'] != report:
        raise ValueError('inconsistent media evidence')
    media = report['media']
    clock = {row['id']: row for row in report['performance']}
    frame = media['cues'][0]['frame']
    if [mark['part'] for mark in media['cues']] != list(PARTS) or any(
            Fraction(*clock[mark['event']]['start']) * FPS != frame for mark in media['cues']):
        raise ValueError('unsynchronized cue attacks')
    change = plan.span('action')[0]
    bpm = plan.data['bpm']

    def seconds(beat):
        return min(change, beat) * 60 / bpm + max(beat - change, Fraction(0)) * 60 / ACTION_BPM

    gaps = []
    for edge in media['edges']:
        end = seconds(plan.span(edge['source'])[1])
        start = seconds(plan.span(edge['target'])[0])
        for pair in edge['voices']:
            left, right = clock[pair['left']], clock[pair['right']]
            gap = end - Fraction(*left['stop']) + Fraction(*right['start']) - start
            if left['pitch'] != right['pitch'] or gap:
                raise ValueError('pitch or timing mismatch at transition')
            gaps.append(int(gap * 1000))
    return dict(frame=frame, route=[row['section'] for row in media['path']], duration=media['duration'],
                seam_gaps_ms=gaps)


def check_project(project):
    parent, child = project['versions']
    before, after = map(check_score, (parent, child))
    old, new = (v['spec']['generator'] for v in (parent, child))
    edit = new['plan']['edit']
    if child['parent'] != parent['version_id'] or edit['parent'] != old['identity'] or edit['score'] != parent['score']:
        raise ValueError('wrong parent')
    if old['harmony'] != new['harmony'] or before['frame'] == after['frame'] or before['route'] == after['route']:
        raise ValueError('expected a new cue and route with unchanged harmony')
    start, end = Plan.restore(old['plan']).span('action')

    def outside(line):
        beat = Fraction(0)
        for event in line:
            if not start <= beat < end:
                yield beat, event
            beat += Fraction(*event['duration'])

    for source, target in zip(parent['score']['voices'], child['score']['voices'], strict=True):
        if source == target or list(outside(source)) != list(outside(target)):
            raise ValueError('expected edits confined to action')
    return [before, after]


def run(seed, *, theme=THEME, frame=144, route=ROUTE):
    selected = choose(composition(seed, theme), seed)
    project = selected.commit()
    original = deepcopy(current(project))
    choose(redirect(selected, frame, route), seed).commit(project)
    if project['versions'][0] != original:
        raise ValueError('parent mutated')
    check_project(project)
    return project


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path')
    parser.add_argument('--theme', type=int, nargs=4, default=THEME)
    parser.add_argument('--frame', type=int, default=144)
    parser.add_argument('--route', nargs='+', default=ROUTE)
    args = parser.parse_args()
    try:
        project = run(args.seed, theme=args.theme, frame=args.frame, route=args.route)
        write_project(project, args.path)
        print(json.dumps(check_project(read_project(args.path))))
    except ValueError as error:
        parser.error(str(error))
