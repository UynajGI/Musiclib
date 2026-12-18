import argparse
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from Services.Composer import (Note, Plan, Rest, current, in_scale, music_rule, read_project,
                               recheck, solve, verify, verify_plan, windows, write_project)


ANSWER = (52, 50, 52, 55, 53)
SUBJECT = (2, 2, 1, 2, 1)
RHYTHM = SUBJECT + (2, 1, 1)
CONSONANCES = (7, 8, 9, 12, 15, 16, 19)


def composition(answer=None):
    plan = Plan(key='C major', meter=(2, 4), parts={'lead': (60, 72), 'answer': (48, 60)},
                sections=[('opening', 2), ('entry', 1), ('suspension', 1), ('variation', 1), ('close', 1)])
    plan = plan.line('lead', [Note(duration=d) for d in RHYTHM])
    if answer is not None:
        notes = [Note(key, d) for key, d in zip(answer, SUBJECT, strict=True)]
        plan = plan.line('answer', [Rest(4), *notes]).lock('answer', ['onset', 'duration', 'pitch', 'rest'])
    plan = plan.canon('lead', 'answer', delay=4, transpose=-12).polyphony()
    plan = plan.require(in_scale('lead'))
    plan = plan.require(music_rule('motion', 'melodic', 'lead', allowed=[-7, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 7]))
    plan = plan.require(music_rule('resolve', 'melodic', 'lead', section='suspension', allowed=[-2, -1]))
    plan = plan.require(music_rule('cadence', 'melodic', 'lead', section='close', allowed=[-5, -2, 3, 4]))
    for section, allowed in [('entry', CONSONANCES), ('suspension', (15, 16, 17)),
                             ('variation', CONSONANCES), ('close', (7, 12))]:
        plan = plan.require(music_rule(section, 'vertical', 'lead', 'answer', section=section, allowed=allowed))
    return plan


def choose(plan, seed):
    result = solve(plan, seed=seed, max_solutions=1)
    if not result.feasible:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    return result.select(result.candidates[0])


def variation(selected):
    plan = selected.result.plan
    span = plan.span('variation')
    old = next(w['active'][0]['key'] for w in windows(selected.candidate.score) if w['start'] == [span[0], 1])
    edit = selected.reopen(part='lead', beats=span, fields=['pitch'])
    return edit.require(music_rule('new_pitch', 'pitch', 'lead', section='variation',
                                   allowed=[key for key in range(60, 73) if key != old]))


def check_score(version):
    spec, score = version['spec'], version['score']
    frozen = spec['generator']
    plan, harmony = Plan.restore(frozen['plan']), frozen['harmony']
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed' or report != frozen['evidence'] or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid score: {report['violations']}")
    if plan.data['edit'] and recheck(plan, score, harmony)['report'] != report:
        raise ValueError('incremental and full checks disagree')
    lead, answer = score['voices']
    for events, durations in ((lead, RHYTHM), (answer, (4, *SUBJECT))):
        if [e['duration'] for e in events] != [[d, 1] for d in durations]:
            raise ValueError('wrong canon rhythm')
    frames = windows(score)
    if answer[0]['pitch'] is not None or any(e['pitch'] is None for e in lead + answer[1:]):
        raise ValueError('expected only the initial four-beat rest')
    notes = {note['id']: note['key'] for frame in frames for note in frame['active']}
    keys = tuple(notes[e['id']] for e in answer[1:])
    if keys != tuple(notes[e['id']] - 12 for e in lead[:len(SUBJECT)]):
        raise ValueError('answer must imitate the subject an octave below')
    preparation, hold, resolution = [w['active'] for w in frames if w['start'] in ([5, 1], [6, 1], [7, 1])]
    if (preparation[0]['id'] != hold[0]['id'] or hold[1]['id'] != resolution[1]['id']
            or preparation[0]['key'] - preparation[1]['key'] not in CONSONANCES
            or hold[0]['key'] - hold[1]['key'] != 17 or resolution[0]['key'] - resolution[1]['key'] not in (15, 16)):
        raise ValueError('expected a prepared 4-3 suspension')
    return keys


def check_projects(projects, answer):
    check_score(current(projects['empty']))
    parent, child = projects['completion']['versions']
    for version in (parent, child):
        if check_score(version) != tuple(answer):
            raise ValueError('fixed answer changed')
    source, target = (v['spec']['generator'] for v in (parent, child))
    edit = target['plan']['edit']
    if (child['parent'] != parent['version_id'] or edit['version_id'] != parent['version_id']
            or edit['parent'] != source['identity'] or edit['score'] != parent['score']
            or edit['harmony'] != source['harmony'] or target['harmony'] != source['harmony']):
        raise ValueError('wrong parent or changed harmony')
    if edit['windows'] != [dict(part='lead', start=[8, 1], end=[10, 1], fields=['pitch'])]:
        raise ValueError('wrong edit window')
    before, fixed = parent['score']['voices']
    after, unchanged = child['score']['voices']
    index = len(SUBJECT)
    if (fixed != unchanged or before[index]['pitch'] == after[index]['pitch']
            or before != [*after[:index], dict(after[index], pitch=before[index]['pitch']), *after[index + 1:]]):
        raise ValueError('expected only a new lead pitch in bar five')


def run(seed, *, answer=ANSWER):
    empty = choose(composition(), seed).commit()
    selected = choose(composition(answer), seed)
    project = selected.commit()
    choose(variation(selected), seed).commit(project)
    projects = {'empty': empty, 'completion': project}
    check_projects(projects, answer)
    return projects


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path', type=Path)
    parser.add_argument('--answer', type=int, nargs=5, default=ANSWER)
    args = parser.parse_args()
    try:
        projects = run(args.seed, answer=args.answer)
        paths = {'empty': args.path.with_stem(f'{args.path.stem}.empty'), 'completion': args.path}
        for name, path in paths.items():
            write_project(projects[name], path)
        check_projects({name: read_project(path) for name, path in paths.items()}, args.answer)
    except ValueError as error:
        parser.error(str(error))
