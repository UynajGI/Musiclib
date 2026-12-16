from Services.Composer import Grammar, Plan, build_score, current, learn_style, solve, verify, write_project


def run(seed):
    plan = Plan.form(key='C major', meter=(2, 4), lengths={'A': 2, 'B': 2, 'C': 2},
                     order=['A', 'B', 'A', 'C'], returns=['lead'],
                     parts={'lead': (64, 84), 'middle': (50, 63), 'bass': (36, 48)})
    plan = plan.orchestrate({'lead': 'violin', 'middle': ('viola', 'pizzicato'), 'bass': 'cello'})
    plan = plan.progression([(2, ['I', 'vi']), (2, ['I', 'IV'])] * 3 + [(2, ['V', 'V7']), (2, 'I')],
                            keys={'B': 'G major'}, cadence='perfectAuthentic')
    sample = build_score([[72, 74, 76, 79, 71, 72, 74, 72]])
    model = learn_style(sample, license='CC0', version='sections-1', width=2,
                        harmony=['I', 'I', 'V', 'I'], phrases=[4])
    plan = plan.style(model)
    grammar = Grammar(4, {'bar': [(1, 'head C(1) S(1)'), (1, 'head C(2)')],
                          'head': [(2, 'C(1) S(1)'), (1, 'C(1) A(1)')]})
    for section, _ in plan.data['sections']:
        phrase = Grammar.bar(4, [(1, 'C(1) S(1) C(1) S(1)')]) if section == 'B' else grammar
        plan = plan.phrase('lead', section, phrase).texture('lead', section, 'melody')
        plan = plan.texture('middle', section, 'accompaniment',
                            pattern=[1, 3, 2, 3] if section != 'B' else [1, 2])
        plan = plan.texture('bass', section, 'bass')
    plan = plan.period('lead', 'A', 'B', motive=2, transpose=7).contour('lead', 'C', ending=1)
    result = solve(plan, seed=seed, max_solutions=1)
    selected = result.select(result.candidates[0])
    project = selected.commit()
    edit = selected.reopen(part='lead', beats=(6, 7), fields=['pitch'])
    revised = solve(edit, seed=seed, max_solutions=2)
    changed = next(x for x in revised.candidates if x.score != selected.candidate.score)
    revised.select(changed).commit(project)
    final = current(project)
    if verify(final['score'], final['spec'])['status'] != 'passed':
        raise ValueError('revision verification failed')
    return project


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('seed', type=int)
    parser.add_argument('path')
    args = parser.parse_args()
    write_project(run(args.seed), args.path)
