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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    form, free = plans()
    result = solve(free, order='smallest_domain', seed=17, max_nodes=50000)
    melodies = {}
    for chosen in result.candidates:
        key = json.dumps([e['pitch'] for e in chosen.score['voices'][0]], sort_keys=True)
        melodies.setdefault(key, chosen)
    if len(melodies) < 2:
        raise ValueError('two distinct melodies required')
    for i, candidate in enumerate(list(melodies.values())[:2]):
        write_project(result.select(candidate).commit(), args.out / f'melody-{i}.json')
    first = result.best_explored[0]
    voice = dict(version=1, voices=[first.score['voices'][0]])
    fixed = form.bind('melody', score=voice, fit='exact').lock('melody', fields=['pitch', 'duration', 'onset', 'rest'])
    completion = solve(fixed, order='harmony_first', seed=17, max_nodes=50000)
    other = next(x for x in completion.candidates if x.score['voices'][1] != first.score['voices'][1])
    if other.score['voices'][0] != voice['voices'][0]:
        raise ValueError('melody changed')
    parent = completion.select(other)
    project = parent.commit()
    edit = parent.reopen(part='bass', beats=(16, 24), fields=['pitch'])
    revision = solve(edit, order='left_to_right', seed=18, max_nodes=5000)
    revision.select(revision.best_explored[0]).commit(project)
    write_project(project, args.out / 'revision.json')
    release.package(result.select(first).commit(), args.out / 'piece.zip', inputs={'seed': 17}, program=__file__)
    stats = dict(free=result.metrics, fixed=completion.metrics, revision=revision.metrics)
    (args.out / 'metrics.json').write_text(json.dumps(stats, indent=2), encoding='utf-8')


if __name__ == '__main__':
    main()
