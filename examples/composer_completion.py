import argparse
from fractions import Fraction
import json
from pathlib import Path

from Services.Composer import (Note, Plan, bass_on_root, current, harmony_at, in_scale, music_rule,
                               read_project, recheck, reopen, solve, verify, verify_plan, write_project)


PARTS = {'lead': (60, 72), 'inner': (53, 60), 'bass': (41, 52)}
MELODY = (Note(64), Note(67), Note(65), Note(69), Note(71, 2), Note(72, 2))
BASS = (Note(48, 2), Note(50, 2), Note(43, 2), Note(48, 2))
CHORDS = ('vi', 'IV', 'V', 'I')
DOMAINS = (('I', 'vi'), ('ii', 'IV'), ('IV', 'V'), ('I', 'vi'))


def composition(*, melody=None, bass=None, chords=None):
    plan = Plan(key='C major', meter=(2, 4), sections=[('opening', 1), ('middle', 1), ('close', 2)],
                parts=PARTS)
    plan = plan.progression([(2, choices) for choices in DOMAINS], cadence='perfectAuthentic')
    plan = plan.require(bass_on_root()).require(in_scale('lead'))
    plan = plan.require(music_rule('melody', 'melodic', 'lead', allowed=[-5, -4, -3, -2, -1, 1, 2, 3, 4, 5]))
    plan = plan.require(music_rule('triads', 'vertical', 'lead', 'bass', modulo_octave=True, allowed=[0, 3, 4, 7]))
    if chords is not None:
        plan = plan.require(harmony_at(list(range(len(DOMAINS)))) == list(chords))
    for part, material in (('lead', melody), ('bass', bass)):
        if material is not None:
            plan = plan.line(part, material).lock(part, ['pitch', 'onset', 'duration', 'rest'])
        elif part == 'lead':
            plan = plan.rhythm_map(part, [[[2], [1, 1]]] * 3 + [[[2]]])
        else:
            plan = plan.rhythm(part, [[2]])
    return plan.rhythm('inner', [[2]])


def choose(plan, seed, suggest=None):
    result = solve(plan, seed=seed, max_solutions=1, suggest=suggest)
    if not result.feasible:
        raise ValueError(f"{result.record['status']}: {result.record['stop']}")
    return result.select(result.candidates[0])


def reharmonize(selected):
    span = selected.result.plan.span('middle')
    edit = selected.reopen(part='bass', beats=span, fields=['pitch', 'harmony'])
    edit = reopen(edit, part='inner', beats=span, fields=['pitch'])
    other = 'IV' if selected.candidate.harmony[1] == 'ii' else 'ii'
    return edit.require(harmony_at([1]) == [other])


def events(line):
    beat = Fraction(0)
    for event in line:
        pitch = event['pitch']
        key = 12 * (pitch['octave'] + 1) + (0, 2, 4, 5, 7, 9, 11)['CDEFGAB'.index(pitch['letter'])] + pitch['alter']
        duration = Fraction(*event['duration'])
        yield beat, key, duration
        beat += duration


def check_score(version):
    spec, score = version['spec'], version['score']
    frozen = spec['generator']
    plan, harmony = Plan.restore(frozen['plan']), frozen['harmony']
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed' or report != frozen['evidence'] or verify(score, spec)['status'] != 'passed':
        raise ValueError(f"invalid score: {report['violations']}")
    if plan.data['edit'] and recheck(plan, score, harmony)['report'] != report:
        raise ValueError('incremental and full checks disagree')
    return {part: list(events(line)) for part, line in zip(plan.data['names'], score['voices'], strict=True)}


def check_projects(projects, *, melody=MELODY, bass=BASS, chords=CHORDS):
    lines = {name: check_score(current(project)) for name, project in projects.items()}
    if lines['empty'] == lines['alternative']:
        raise ValueError('expected two different realizations')
    parent, child = projects['melody']['versions']
    original = check_score(parent)
    for line, notes in ((original['lead'], melody), (lines['melody']['lead'], melody), (lines['bass']['bass'], bass)):
        beat = Fraction(0)
        for event, note in zip(line, notes, strict=True):
            if event != (beat, note.pitch, note.duration):
                raise ValueError(f'fixed note changed at beat {beat}')
            beat += note.duration
    fixed = current(projects['chords'])['spec']['generator']
    for bar, (symbol, slot, expected) in enumerate(zip(fixed['harmony'], fixed['plan']['track'], chords, strict=True)):
        if (symbol, Fraction(*slot['start']), Fraction(*slot['end'])) != (expected, 2 * bar, 2 * bar + 2):
            raise ValueError(f'fixed chord changed at bar {bar}')
    source, target = (v['spec']['generator'] for v in (parent, child))
    if child['parent'] != parent['version_id'] or target['plan']['edit']['parent'] != source['identity']:
        raise ValueError('wrong parent')
    changed = [i for i, (a, b) in enumerate(zip(source['harmony'], target['harmony'], strict=True)) if a != b]
    if changed != [1] or original['bass'] == lines['melody']['bass']:
        raise ValueError('expected a new chord and bass note in the middle bar')
    for part, line in original.items():
        for before, after in zip(line, lines['melody'][part], strict=True):
            if before != after and (part == 'lead' or before[0] != 2 or before[::2] != after[::2]):
                raise ValueError(f'unexpected edit to {part} at beat {before[0]}')
    return {name: [v['spec']['generator']['harmony'] for v in project['versions']] for name, project in projects.items()}


def run(seed, *, melody=MELODY, bass=BASS, chords=CHORDS):
    empty = composition()
    first = choose(empty, seed)

    def alternatives(state, variable):
        return [v for v in state['domains'][variable] if v != first.candidate.assignment.get(variable)]

    second = choose(empty, seed, alternatives)
    selected = choose(composition(melody=melody), seed)
    projects = {'empty': first.commit(), 'alternative': second.commit(), 'melody': selected.commit(),
                'bass': choose(composition(bass=bass), seed).commit(),
                'chords': choose(composition(chords=chords), seed).commit()}
    choose(reharmonize(selected), seed).commit(projects['melody'])
    check_projects(projects, melody=melody, bass=bass, chords=chords)
    return projects


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path', type=Path)
    args = parser.parse_args()
    try:
        restored = {}
        for name, project in run(args.seed).items():
            path = args.path if name == 'melody' else args.path.with_stem(f'{args.path.stem}.{name}')
            write_project(project, path)
            restored[name] = read_project(path)
        print(json.dumps(check_projects(restored)))
    except ValueError as error:
        parser.error(str(error))
