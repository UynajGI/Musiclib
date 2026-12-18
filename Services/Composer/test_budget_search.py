from itertools import permutations
import unittest

from Services.Composer import interval_series, search_sequence
from Services.Composer.budget_search import _row_choices
from examples.composer_search_peer import check, melody


def branch(prefix):
    if not prefix:
        return [1, 2]
    return [] if prefix == (1,) else [3]


def dead_ends(prefix):
    return (1, 2, 3) if len(prefix) < 2 else ()


class SearchTests(unittest.TestCase):
    def test_budget(self):
        for budget in range(3):
            report = search_sequence(2, branch, max_nodes=budget)
            self.assertEqual((report['status'], report['nodes']), ('max_nodes', budget))
        self.assertEqual(search_sequence(2, branch, max_nodes=3)['witness'], [2, 3])
        self.assertEqual(search_sequence(2, branch, preference=lambda xs,x: x)['nodes'], 2)
        self.assertEqual(search_sequence(2, lambda xs: [])['status'], 'infeasible')
        for kwargs in ({'max_nodes': -1}, {'workers': 0}, {'max_nodes': True}):
            with self.assertRaises(ValueError):
                search_sequence(2, branch, **kwargs)

    def test_partitions(self):
        report = search_sequence(2, branch, max_nodes=3, workers=2)
        self.assertEqual([p['status'] for p in report['partitions']], ['infeasible', 'max_nodes'])
        self.assertEqual((report['nodes'], report['status']), (3, 'max_nodes'))
        report = search_sequence(2, branch, max_nodes=4, workers=2)
        self.assertEqual((report['nodes'], report['witness']), (4, [2, 3]))

    def test_dynamic_scheduling_redistributes_budget(self):
        report = search_sequence(2, branch, max_nodes=3, workers=2, scheduling='dynamic')
        self.assertEqual((report['status'], report['witness'], report['nodes']), ('feasible', [2, 3], 3))
        self.assertEqual((report['scheduling'], report['workers']), ('dynamic', 2))
        self.assertEqual(search_sequence(2, branch, max_nodes=2, workers=2, scheduling='dynamic')['status'], 'max_nodes')
        with self.assertRaises(ValueError):
            search_sequence(2, branch, scheduling='adaptive')

    def test_dynamic_keeps_untried_alternatives(self):
        reference = search_sequence(3, dead_ends, max_nodes=100)
        self.assertEqual((reference['status'], reference['nodes']), ('infeasible', 17))
        for budget, expected in ((0, 'max_nodes'), (16, 'max_nodes'), (17, 'infeasible')):
            report = search_sequence(3, dead_ends, max_nodes=budget, workers=2, scheduling='dynamic')
            self.assertEqual((report['status'], report['nodes']), (expected, budget))
            self.assertEqual(sum(p['nodes'] for p in report['partitions']), budget)
        forced = interval_series(2, workers=2, max_nodes=1, scheduling='dynamic')
        self.assertEqual((forced['nodes'], forced['witness']), (1, [0, 1]))

    def test_small_domains(self):
        for size in (2, 4, 6, 8):
            rows = [(0,) + p for p in permutations(range(1, size))]
            valid = [r for r in rows if len({(b-a)%size for a,b in zip(r,r[1:])}) == size-1]
            prefixes = [()]
            for _ in range(size):
                prefixes = [p + (x,) for p in prefixes for x in _row_choices(size, p)]
            self.assertEqual(prefixes, valid)
            self.assertEqual(interval_series(size)['witness'], list(valid[0]))
        with self.assertRaises(ValueError):
            interval_series(5)
        with self.assertRaises(ValueError):
            check(0, list(range(24)))

    def test_parallel_interval_budget(self):
        for scheduling in ('static', 'dynamic'):
            result = interval_series(24, max_nodes=100000, workers=2, scheduling=scheduling)
            self.assertEqual(result['status'], 'feasible')
            self.assertLessEqual(result['nodes'], 100000)
            check(0, result['witness'])

    def test_preferences(self):
        for case in range(1, 6):
            guided = melody(case, 32, True)
            ascending = melody(case, 32, False)
            self.assertEqual(guided['nodes'], 8 if case == 1 else 13)
            self.assertEqual(guided['nodes'], ascending['nodes'])
            self.assertGreater(check(case, guided['witness']), check(case, ascending['witness']))
            self.assertEqual(melody(case, guided['nodes']-1, True)['status'], 'max_nodes')
        with self.assertRaises(ValueError):
            check(1, [50]*6+[53])
        with self.assertRaises(ValueError):
            check(2, [60]*12)
