from copy import deepcopy
import unittest

from Services.Composer import Note, Plan, Rest, parallel_perfect_rule, solve, verify_plan
from Services.Composer.composer import digest
from Services.Composer.generator_check import midi
from Services.Composer.section_search import solve_sections


def _return_form():
    parts = {'x': (60, 84), 'y': (48, 72)}
    rules = [parallel_perfect_rule('palestrina')]
    settings = dict(meter=(1, 4), parts=parts, rules=rules)
    form = {'I': {'intro': {'start': 1}, 'opening': {'theme': 1}, 'development': {'bridge': 1},
                  'finale': {'return': 1, 'end': 1}}}
    whole = Plan.movements(key='C major', movements=form, **settings)
    domain = [67, 79, 64]
    upper = [Note(72, id='start'), Note(domain, id='theme'), Note(64, id='bridge'),
             Note(domain, id='return'), Note(81, id='end')]
    lower = [Note(k, id=f'bass{i}') for i, k in enumerate((60, 60, 60, 60, 62))]
    whole = whole.line('x', upper).line('y', lower)
    whole = whole.progression([(1, s) for s in ('I', 'I', 'I', 'IV', 'V')],
                              keys={'I/finale': 'G major'}, functional=False)
    whole = whole.share('x', source='I/opening/theme', target='I/finale/return', fields=['theme'])
    whole = whole.density('x', 'I', minimum=5, maximum=5)
    sections = {}
    for i, name in enumerate(('intro', 'opening', 'development')):
        plan = Plan(key='C major', sections=[(name, 1)], **settings)
        sections['I/' + name] = plan.line('x', [upper[i]]).line('y', [lower[i]])

    def finale(state):
        theme, = state.themes
        goal, = state.remaining
        plan = Plan(key=state.key, sections=[('return', 1), ('end', 1)], **settings)
        plan = plan.progression([(1, 'IV'), (1, 'V')], functional=False)
        plan = plan.line('x', [Note(theme['events'][0]['pitch'], id='return'), upper[-1]])
        plan = plan.line('y', [Note(state.incoming['y']['pitch'], id='bass3'), lower[-1]])
        return plan.density('x', 'return', minimum=goal['minimum'] - 1, maximum=goal['maximum'] - 1)

    sections['I/finale'] = finale
    return whole, sections


class SectionSearch(unittest.TestCase):
    def test_resume_twice_and_compare_with_whole(self):
        whole, sections = _return_form()
        result = solve_sections(whole, sections, max_backtracks=2)
        self.assertEqual(result.record['stop'], 'verified')
        self.assertEqual(result.record['backtracks'], 2)
        attempts = result.record['attempts']
        self.assertEqual(result.record['nodes'], sum(a['nodes'] for a in attempts))
        returns = [a for a in attempts if a['section'] == 'I/finale']
        self.assertEqual([midi(a['state']['themes'][0]['events'][0]) for a in returns], [67, 79, 64])
        for attempt in returns[:2]:
            self.assertIn('parallel-perfect', attempt['conflicts'])
        for attempt in returns:
            state = attempt['state']
            self.assertEqual((state['previous_key'], state['previous_chord'], state['key']),
                             ('C major', 'I', 'G major'))
            self.assertEqual(state['incoming'], {p: v[2] for p, v in zip(('x', 'y'), result.score['voices'])})
            self.assertEqual(state['remaining'], [dict(part='x', section='I', minimum=2, maximum=2)])
        first = [[voice[0]] for voice in result.score['voices']]
        frozen = digest([first, result.harmony[:1]])
        self.assertEqual([a['section'] for a in attempts].count('I/intro'), 1)
        retries = [a for a in attempts if a['reopened']]
        self.assertEqual(len(retries), 2)
        for retry in retries:
            self.assertEqual(retry['frozen'], {'I/intro': frozen})
            self.assertEqual(retry['reopened'], ['I/opening', 'I/development'])
            self.assertEqual(retry['open'], ['I/opening', 'I/development', 'I/finale'])
        self.assertEqual(result.record['spans']['I/opening'], [[1, 1], [2, 1]])
        reference, = solve(whole, order='segmented', max_solutions=None).candidates
        self.assertEqual((result.score, result.harmony), (reference.score, reference.harmony))
        self.assertEqual(result.evidence, verify_plan(whole, result.score, result.harmony))
        self.assertEqual(result.evidence['densities'][0]['attacks'], 5)
        changed = deepcopy(result.score)
        changed['voices'][0][3]['pitch'] = returns[0]['state']['themes'][0]['events'][0]['pitch']
        report = verify_plan(whole, changed, result.harmony)
        self.assertIn('return', [issue['kind'] for issue in report['violations']])

    def test_shared_budgets(self):
        whole, sections = _return_form()
        solved = solve_sections(whole, sections, max_backtracks=2)
        for limit in (0, 1):
            blocked = solve_sections(whole, sections, max_backtracks=limit)
            self.assertIsNone(blocked.score)
            self.assertEqual(blocked.record['status'], 'budget_exhausted')
            self.assertEqual(blocked.record['stop'], 'max_backtracks')
            self.assertEqual(blocked.record['backtracks'], limit)
            trace = blocked.record['attempts']
            self.assertEqual(trace, solved.record['attempts'][:len(trace)])
        total = solved.record['nodes']
        for limit in (0, 1, total - 1):
            blocked = solve_sections(whole, sections, max_backtracks=2, max_nodes=limit)
            self.assertIsNone(blocked.score)
            self.assertEqual(blocked.record['stop'], 'max_nodes')
            self.assertEqual(blocked.record['nodes'], limit)
        exact = solve_sections(whole, sections, max_backtracks=2, max_nodes=total)
        self.assertEqual(exact.score, solved.score)

    def test_whole_conflict_reopens_last_choice(self):
        settings = dict(key='C major', meter=(1, 4), parts={'x': (60, 72)})
        whole = Plan(sections=[('A', 1), ('B', 1)], **settings)
        whole = whole.line('x', [Note(60), Note([62, 60])]).share('x', source='A', target='B', fields=['theme'])
        sections = {'A': Plan(sections=[('a', 1)], **settings).line('x', [Note(60)]),
                    'B': Plan(sections=[('b', 1)], **settings).line('x', [Note([62, 60])])}
        result = solve_sections(whole, sections, max_backtracks=1)
        first, rejected, retry = result.record['attempts']
        self.assertIn('return', [v['kind'] for v in rejected['violations']])
        self.assertEqual(retry['reopened'], ['B'])
        self.assertEqual(retry['frozen'], {'A': first['candidate']})
        reference, = solve(whole, max_solutions=None).candidates
        self.assertEqual(result.score, reference.score)
        sections['B'] = Plan(sections=[('b', 1)], **settings).line('x', [Note(62)])
        impossible = solve_sections(whole, sections, max_backtracks=4)
        self.assertEqual(impossible.record['status'], 'infeasible_in_domain')
        self.assertIsNone(impossible.score)

    def test_attack_budget_recomputed_after_rest(self):
        settings = dict(key='C major', meter=(1, 4), parts={'x': (60, 72)})
        whole = Plan(sections=[('A', 1), ('B', 1)], **settings).density('x', None, minimum=1, maximum=1)
        opening = Plan(sections=[('a', 1)], **settings).rhythm('x', [[Note(60)], [Rest()]])
        ending = Plan(sections=[('b', 1)], **settings).line('x', [Note(62)])
        result = solve_sections(whole, {'A': opening, 'B': ending}, max_backtracks=1)
        self.assertEqual(result.record['stop'], 'verified')
        self.assertEqual([midi(e) for e in result.score['voices'][0]], [None, 62])
        endings = [a for a in result.record['attempts'] if a['section'] == 'B']
        self.assertEqual([a['state']['remaining'][0]['minimum'] for a in endings], [0, 1])
        self.assertIn('attack_count', endings[0]['conflicts'])

    def test_reject_misaligned_plans_and_invalid_limits(self):
        whole, sections = _return_form()
        with self.assertRaisesRegex(ValueError, 'cover'):
            solve_sections(whole, dict(list(sections.items())[:-1]), max_backtracks=0)
        for args in (dict(max_backtracks=-1), dict(max_backtracks=True), dict(max_backtracks=0, max_nodes=-1)):
            with self.assertRaisesRegex(ValueError, 'budgets'):
                solve_sections(whole, sections, **args)
        sections['I/intro'] = Plan(key='G major', meter=(1, 4), parts={'x': (60, 84), 'y': (48, 72)},
                                   sections=[('a', 1)])
        with self.assertRaisesRegex(ValueError, 'grid or key'):
            solve_sections(whole, sections, max_backtracks=0)
