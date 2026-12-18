from itertools import product
import unittest

from examples.composer_rhythm_peer import checked, compare_budget
from Services.Composer.test_rhythm_optimization import minimum


SOLVERS = ('optimize_rhythm', 'search_sequence')


class RhythmBudgetTests(unittest.TestCase):
    def test_small_domains_match_exhaustive_minimum(self):
        for lengths in ((1,), (1, 2), (2, 2), (2, 1, 2), (3, 2, 1), (4,)):
            for repeats in product((1, 2), repeat=len(lengths)):
                for distance in (0, 2):
                    expected = minimum(lengths, repeats, 3, distance)
                    limits = dict(max_duration=3, max_distance=distance)
                    case = compare_budget(lengths, repeats, max_nodes=50000, **limits)
                    for solver in SOLVERS:
                        with self.subTest(lengths=lengths, repeats=repeats, distance=distance, solver=solver):
                            report = case[solver]
                            self.assertTrue(report['complete'])
                            self.assertFalse(report['budget_exhausted'])
                            self.assertIs(report['feasible'], expected is not None)
                            self.assertIs(report['optimal'], expected is not None)
                            self.assertLessEqual(report['nodes'], case['max_nodes'])
                            if expected is None:
                                self.assertIsNone(report['witness'])
                                self.assertIsNone(report['rechecked'])
                                continue
                            step = dict(voices=report['witness'], cost=expected)
                            self.assertEqual(checked(lengths, repeats, step, **limits), report['rechecked'])

    def test_budget_counts_catalog_and_search_before_first_witness(self):
        case = compare_budget([2, 2], [2, 2], max_nodes=1, max_duration=3)
        for solver in SOLVERS:
            report = case[solver]
            self.assertEqual(report['nodes'], 1)
            self.assertEqual(report['stop'], 'max_nodes')
            self.assertTrue(report['budget_exhausted'])
            self.assertFalse(report['optimal'])
            self.assertIsNone(report['feasible'])
            self.assertIsNone(report['witness'])
        for limit in (None, True, 0, -1):
            with self.assertRaises(ValueError):
                compare_budget([1], [1], max_nodes=limit)

    def test_incumbent_survives_interruption_and_proof_shares_cap(self):
        def run(limit):
            return compare_budget([1, 1], [2, 2], max_nodes=limit, max_duration=3, max_distance=0)

        full = run(100)
        for solver in SOLVERS:
            report = full[solver]
            self.assertTrue(report['optimal'])
            self.assertEqual(report['rechecked']['cost'], 2)
            self.assertGreater(report['nodes'], report['improvements'][0]['nodes'])
            for limit in range(report['improvements'][0]['nodes'], report['nodes']):
                partial = run(limit)[solver]
                self.assertEqual(partial['nodes'], limit)
                self.assertTrue(partial['feasible'])
                self.assertTrue(partial['budget_exhausted'])
                self.assertFalse(partial['optimal'])
                self.assertEqual(partial['witness'], report['witness'])
            self.assertTrue(run(report['nodes'])[solver]['optimal'])
        remaining = full['max_nodes']
        for attempt in full['search_sequence']['passes']:
            self.assertEqual(attempt['max_nodes'], remaining)
            remaining -= attempt['nodes']
        self.assertEqual(full['max_nodes']-remaining, full['search_sequence']['nodes'])

    def test_recheck_enforces_custom_domain(self):
        step = dict(voices=[[2], [3]], cost=1)
        for limits in (dict(max_duration=2), dict(max_distance=0)):
            with self.assertRaises(ValueError):
                checked([1, 1], [1, 1], step, **limits)
