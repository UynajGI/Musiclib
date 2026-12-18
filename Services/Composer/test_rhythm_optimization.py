from itertools import accumulate, permutations, product
import unittest

from examples.composer_rhythm_peer import checked, problems, summarize
from Services.Composer import Note, Plan, optimize_rhythm, solve, solve_rhythm, verify_plan


def minimum(lengths, repetitions, limit, distance):
    costs = []
    for patterns in product(*(permutations(range(1, limit+1), n) for n in lengths)):
        events = [list(accumulate(p*r, initial=0)) for p, r in zip(patterns, repetitions)]
        ends = [v[-1] for v in events]
        if max(ends)-min(ends) <= distance:
            starts = [t for v in events for t in v[:-1]]
            costs.append(len(starts)-len(set(starts)))
    return min(costs, default=None)


class RhythmOptimizationTests(unittest.TestCase):
    def test_matches_exhaustive_optimum(self):
        for lengths in ((1,), (1, 2), (2, 2), (2, 1, 2), (3, 2, 1)):
            for repetitions in product((1, 2), repeat=len(lengths)):
                for distance in (0, 2):
                    with self.subTest(lengths=lengths, repetitions=repetitions, distance=distance):
                        expected = minimum(lengths, repetitions, 3, distance)
                        result = optimize_rhythm(lengths, repetitions, max_duration=3, max_distance=distance)
                        self.assertTrue(result['complete'])
                        best = summarize(lengths, repetitions, result)['best']
                        self.assertEqual(best and best['cost'], expected)
                        if best:
                            self.assertLessEqual(max(best['ends'])-min(best['ends']), distance)
                            self.assertLessEqual(max(map(max, result['improvements'][-1]['voices'])), 3)

    def test_budget_and_infeasibility(self):
        interrupted = optimize_rhythm([2, 3], [3, 2], max_nodes=4)
        self.assertEqual(interrupted['nodes'], 4)
        self.assertEqual(interrupted['stop'], 'max_nodes')
        self.assertFalse(interrupted['complete'])
        self.assertEqual(interrupted['improvements'], [])
        impossible = optimize_rhythm([3], [1], max_duration=2)
        self.assertTrue(impossible['complete'])
        self.assertEqual(impossible['improvements'], [])
        for args in (dict(max_distance=-1), dict(max_duration=0), dict(timeout_ms=True), dict(max_nodes=0)):
            with self.assertRaises(ValueError):
                optimize_rhythm([1], [1], **args)
        for lengths, repeats in (([], []), ([1], [2, 3]), ([True], [3]), ([1], [0])):
            with self.assertRaises(ValueError):
                optimize_rhythm(lengths, repeats)

    def test_fixed_end_and_plan(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)], pickup=1,
                    meter_changes={1: (2, 4)}, parts={'lead': (60, 72), 'bass': (36, 48)})
        result = optimize_rhythm([1, 2], [1, 2], max_duration=6, end_units=6)
        rows = result['improvements'][-1]['voices']
        self.assertEqual(list(map(sum, rows)), [6, 6])
        filled = plan.optimized_rhythm(['bass', 'lead'], result, unit='1/2')
        self.assertEqual(plan.data['lines'], {})
        self.assertEqual(filled, Plan.restore(filled.data))
        self.assertTrue(all('pitch' not in e for line in filled.data['lines'].values() for e in line))
        candidate, = solve(filled, max_solutions=1).candidates
        lead, bass = candidate.score['voices']
        self.assertEqual([e['duration'] for e in bass], [[3, 1]])
        self.assertEqual([e['duration'] for e in lead], [e['duration'] for e in filled.data['lines']['lead']])
        self.assertEqual(verify_plan(filled, candidate.score, candidate.harmony)['status'], 'passed')
        self.assertFalse(optimize_rhythm([2], [2], end_units=5)['improvements'])
        for end in (0, True, '6'):
            with self.assertRaises(ValueError):
                optimize_rhythm([2], [2], end_units=end)

    def test_padding_and_conflicts(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (60, 72), 'b': (48, 60)})
        result = optimize_rhythm([1, 1], [1, 2], max_duration=2)
        parts = ['a', 'b']
        padded = plan.optimized_rhythm(parts, result, unit=1, fit='pad')
        self.assertEqual(padded.data['lines']['a'][-1]['origin'],
                         [dict(source='optimize_rhythm', voice=0, unit=[1, 1], fit='pad', added=[2, 1])])
        self.assertEqual(padded.data['lines']['b'][1]['origin'],
                         [dict(source='optimize_rhythm', voice=1, unit=[1, 1], event=1, units=2)])
        candidate, = solve(padded, max_solutions=1).candidates
        a, b = candidate.score['voices']
        self.assertIsNone(a[-1]['pitch'])
        self.assertEqual(a[-1]['duration'], [2, 1])
        self.assertIsNotNone(b[-1]['pitch'])
        for unit in (0, True, -1, 0.5, 2):
            with self.assertRaises(ValueError):
                plan.optimized_rhythm(parts, result, unit=unit, fit='pad')
        for names in (['a'], ['a', 'a'], ['a', 'absent'], 'ab'):
            with self.assertRaises(ValueError):
                plan.optimized_rhythm(names, result, unit=1, fit='pad')
        for rows in ([], [[0], [1]], [[True], [1]], [[1], []]):
            with self.assertRaises(ValueError):
                plan.optimized_rhythm(parts, dict(improvements=[dict(voices=rows)]), unit=1, fit='pad')
        with self.assertRaises(ValueError):
            plan.optimized_rhythm(parts, dict(improvements=[]), unit=1)
        with self.assertRaises(ValueError):
            plan.optimized_rhythm(parts, result, unit=1)
        with self.assertRaises(ValueError):
            plan.optimized_rhythm(parts, result, unit=1, fit='crop')
        for occupied in (plan.line('b', [Note(48, 4)]), plan.rhythm('b', [[4]])):
            with self.assertRaises(ValueError):
                occupied.optimized_rhythm(parts, result, unit=1, fit='pad')

    def test_joint_search_backtracks_and_shares_budget(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={'bass': (48, 55)})
        plan = plan.progression([(1, 'I'), (2, 'V')], functional=False)
        first = optimize_rhythm([2], [1], max_duration=2, end_units=3)
        self.assertFalse(solve(plan.optimized_rhythm(['bass'], first, unit=1)).feasible)
        result, report = solve_rhythm(plan, ['bass'], [2], [1], unit=1, max_duration=2)
        self.assertTrue(result.feasible and report['complete'])
        self.assertEqual(report['improvements'][-1]['voices'], [[1, 2]])
        self.assertEqual(report['attempts'], 2)
        self.assertEqual(report['nodes'], 4 + report['score_nodes'])
        self.assertEqual(result.plan.data['lines']['bass'][0]['duration'], [1, 1])
        for n in range(1, report['nodes']):
            bounded, partial = solve_rhythm(plan, ['bass'], [2], [1], unit=1, max_duration=2, max_nodes=n)
            self.assertIsNone(bounded)
            self.assertFalse(partial['complete'])
            self.assertEqual((partial['nodes'], partial['stop']), (n, 'max_nodes'))
        impossible, final = solve_rhythm(plan, ['bass'], [1], [1], unit=1, max_duration=3)
        self.assertIsNone(impossible)
        self.assertTrue(final['complete'])
        with self.assertRaises(ValueError):
            solve_rhythm(plan, ['bass'], [1], [1], unit=2)

    def test_reject_invalid_witness(self):
        step = dict(voices=[[1, 2, 1, 2], [3, 3]], starts=[[0, 1, 3, 4], [0, 3]], cost=2)
        self.assertEqual(checked([2, 1], [2, 2], step)['distinct'], 4)
        for changed in (dict(cost=1), dict(starts=[[0, 1, 3, 4], [0, 4]]),
                        dict(voices=[[1, 2, 2, 1], [3, 3]]), dict(voices=[[1, 1, 1, 1], [3, 3]]),
                        dict(voices=[[1, 2, 1, 2], [11, 11]]), dict(voices=[[1, 2, 1, 2], [12, 12]])):
            with self.assertRaises(ValueError):
                checked([2, 1], [2, 2], step | changed)
        with self.assertRaises(ValueError):
            list(problems(b'changed upstream script'))
