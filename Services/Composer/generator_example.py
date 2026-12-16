import argparse
import json
from pathlib import Path

from Services.Composer import (
    Grammar, Plan, bass_on_root, chord_tone_on_downbeat, final_degree, harmony_at,
    in_scale, melodic_motion, parallel_perfect_rule, solve, write_project,
)
from Services.Composer import release


def plans():
    base = Plan(key='C major', meter=(4, 4), sections=[('A', 4), ('B', 4)],
                parts={'melody': (60, 79), 'bass': (36, 55)}, rules=[parallel_perfect_rule('palestrina')])
    form = base.harmony(choices=['I', 'ii', 'IV', 'V', 'vi'], unit='bar')
    form = form.require(harmony_at(bars=[6, 7]) == ['V', 'I'])
    form = form.rhythm('bass', bars=[(4,)])
    form = form.require(bass_on_root()).require(final_degree('melody', 1))
    grammar = Grammar.bar(length=4, alternatives=[(3, 'C(1) S(1) A(1) C(1)'), (2, 'C(1) S(1/2) S(1/2) C(2)')])
    free = form.rhythm('melody', bars=[(1, 1, 1, 1), (1, (1, 2), (1, 2), 2)])
    free = free.propose('melody', grammar, section='A')
    free = free.share('melody', source='A', target='B', fields=['rhythm'])
    free = free.require(in_scale('melody')).require(chord_tone_on_downbeat('melody'))
    return form, free.prefer(melodic_motion('melody'), weight=(1, 3))


def run(seed):
    _, free = plans()
    result = solve(free, seed=seed, max_nodes=50000)
    if not result.feasible:
        raise RuntimeError(result.record['stop'])
    return result.select(result.best_explored[0]).commit()


def melodies(plan, seed):
    selected = []
    for trial in range(seed, seed + 12):
        result = solve(plan, seed=trial, max_nodes=50000)
        if not result.feasible:
            continue
        chosen = result.best_explored[0]
        pitches = [e['pitch'] for e in chosen.score['voices'][0]]
        distinct = {tuple(sorted(p.items())) for p in pitches}
        if len(distinct) < 5 or max(pitches.count(p) for p in pitches) > len(pitches) // 2:
            continue
        if selected:
            prior = selected[0].candidate.score['voices'][0]
            differences = sum(e['pitch'] != p for e, p in zip(prior, pitches, strict=True))
            if differences < len(pitches) // 2:
                continue
        selected.append(result.select(chosen))
        if len(selected) == 2:
            return selected
    raise ValueError('no two sufficiently distinct melodies within seed budget')


def revise_bass(form, first, seed):
    voice = dict(version=1, voices=[first.score['voices'][0]])
    fixed = form.bind('melody', score=voice, fit='exact').lock('melody', fields=['pitch', 'duration', 'onset', 'rest'])
    for trial in range(seed, seed + 8):
        completion = solve(fixed, order='harmony_first', seed=trial, max_nodes=50000)
        for other in completion.candidates:
            bass = other.score['voices'][1]
            if bass == first.score['voices'][1]:
                continue
            if other.score['voices'][0] != voice['voices'][0]:
                raise ValueError('melody changed')
            parent = completion.select(other)
            project = parent.commit()
            edit = parent.reopen(part='bass', beats=(16, 24), fields=['pitch'])
            revision = solve(edit, order='left_to_right', seed=trial + 1, max_nodes=5000, max_solutions=None)
            changed = [x for x in revision.candidates if x.score['voices'][1][4:6] != bass[4:6]]
            if changed:
                revision.select(min(changed, key=lambda x: x.cost)).commit(project)
                return project, completion.metrics, revision.metrics
    raise ValueError('no changed bass within the writable window and seed budget')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    form, free = plans()
    first, second = melodies(free, 17)
    piece = first.commit()
    write_project(piece, args.out / 'melody-0.json')
    write_project(second.commit(), args.out / 'melody-1.json')
    project, fixed, revision = revise_bass(form, first.candidate, 17)
    write_project(project, args.out / 'revision.json')
    release.package(piece, args.out / 'piece.zip', inputs={'seed': first.result.record['seed']}, program=__file__)
    stats = dict(free=first.result.metrics, alternate=second.result.metrics, fixed=fixed, revision=revision)
    (args.out / 'metrics.json').write_text(json.dumps(stats, indent=2), encoding='utf-8')


if __name__ == '__main__':
    main()
