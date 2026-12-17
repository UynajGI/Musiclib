from copy import deepcopy
from dataclasses import replace
from itertools import product
import unittest

from Services.Composer import Canon, solve_canon as solve
from examples.composer_canon_peer import CASES, _windows, check, extract


class CanonTests(unittest.TestCase):
    def test_example_variants(self):
        for name, spec in CASES.items():
            with self.subTest(case=name):
                result = solve(spec)
                self.assertEqual(result.status, 'solved')
                self.assertEqual(result.evidence['status'], 'passed')
                a, b = extract(result.score)
                report = check(spec, (a, b))
                self.assertEqual(report['rest'], [0, 16])
                self.assertEqual(sum(end - start for start, end, *_ in report['windows']), report['end'] - 16)
                if name == 'default':
                    self.assertGreater(report['passing'], 0)
                    self.assertNotEqual(a[10][2:], b[10][2:])

    def test_budget_and_impossibility(self):
        spec = Canon()
        result = solve(spec, max_nodes=1)
        self.assertEqual((result.status, result.nodes, result.score), ('node_limit', 1, None))
        for change in ({'transpose': 24}, {'delay': 1}, {'ranges': ((60, 60), (60, 60)),
                                                      'counts': (4, 3), 'delay': 8, 'imitate': 1}):
            self.assertEqual(solve(replace(spec, **change)).status, 'infeasible')
        with self.assertRaises(ValueError):
            solve(spec, max_nodes=0)
        with self.assertRaises(ValueError):
            Canon(imitate=16)

    def test_rhythm_backtracking(self):
        spec = Canon(counts=(5, 3), delay=12, imitate=2)
        result = solve(spec)
        self.assertGreater(result.rhythms, 1)
        check(spec, extract(result.score))
        self.assertEqual(solve(spec, max_nodes=result.nodes - 1).status, 'node_limit')
        self.assertEqual(solve(spec, max_nodes=result.nodes).score, result.score)

    def test_small_domain_exhaustion(self):
        def candidates(low, high, n, start):
            for durations in product((2, 4, 8), repeat=n - 2):
                for keys in product((p for p in (57, 59, 60, 62, 64) if low <= p <= high), repeat=n):
                    t, row = start, []
                    for d, k in zip((8, *durations, 8), keys, strict=True):
                        row.append((t, t + d, k))
                        t += d
                    if t % 8 == 0 and all(0 < abs(x - y) < 4 for x, y in zip(keys, keys[1:])):
                        yield row

        for shift in (0, -3, -1, 2):
            spec = Canon(counts=(4, 3), ranges=((57, 64), (57, 64)), delay=8, transpose=shift, imitate=1)
            solutions = []
            for a, b in product(candidates(57, 64, 4, 0), candidates(57, 64, 3, 8)):
                try:
                    check(spec, (a, b))
                except ValueError:
                    continue
                solutions.append((a, b))
            result = solve(spec)
            self.assertEqual(result.status, 'solved' if solutions else 'infeasible')
            if solutions:
                self.assertIn(extract(result.score), solutions)

    def test_entries_and_motif(self):
        spec = Canon()
        score = solve(spec).score
        shortened = deepcopy(score)
        shortened['voices'][1].pop(0)
        with self.assertRaisesRegex(ValueError, 'rest'):
            extract(shortened)
        lines = extract(score)
        with self.assertRaisesRegex(ValueError, 'imitation'):
            check(replace(spec, transpose=7), lines)
        with self.assertRaisesRegex(ValueError, 'imitation'):
            check(replace(spec, imitate=11), lines)
        with self.assertRaisesRegex(ValueError, 'entry'):
            check(replace(spec, delay=8), lines)
        a, b = lines
        t, end, key = a[1]
        for event, reason in [((t, end, 61), 'pitch domain'), ((t, end, a[0][2]), 'melodic interval'),
                              ((t + 1, end, key), 'gap')]:
            with self.assertRaisesRegex(ValueError, reason):
                check(spec, ([a[0], event, *a[2:]], b))

    def test_passing_and_parallel_windows(self):
        a = [(0, 4, 60), (4, 6, 62), (6, 8, 64)]
        b = [(0, 2, 57), (2, 6, 60), (6, 8, 60)]
        self.assertEqual(sum(w[-1] for w in _windows(a, b)), 1)
        self.assertEqual(sum(w[-1] for w in _windows(b, a)), 1)
        for line in ([*a[:2], (6, 8, 60)], [*a[:2], (6, 8, 65)]):
            with self.assertRaisesRegex(ValueError, 'dissonance'):
                _windows(line, b)
        with self.assertRaisesRegex(ValueError, 'dissonance'):
            _windows(a, b[1:])
        for distance in (0, 7, 12):
            with self.assertRaisesRegex(ValueError, 'parallel'):
                _windows(a, [(t, end, key + distance) for t, end, key in a])
        self.assertEqual(_windows(a, [(8, 10, 65)]), [])


if __name__ == '__main__':
    unittest.main()
