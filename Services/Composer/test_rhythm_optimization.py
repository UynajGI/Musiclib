from itertools import accumulate, permutations, product
import unittest

from examples.composer_rhythm_peer import checked, problems, summarize
from Services.Composer.rhythm_optimization import optimize_rhythm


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
