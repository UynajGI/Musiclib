import json
import os
import unittest
from pathlib import Path

import numpy as np

from Services.Benchmark.v3.p1_design import _icc, grid, simulate
from Services.Benchmark.v3.p1_study import cohort, historical
from Services.Benchmark.v3.statistics import icc


class DesignTest(unittest.TestCase):
    def setUp(self):
        self.cols = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h']
        self.forms = ['reference']*4 + ['target']*4
        self.strata = ['a', 'a', 'b', 'b']*2
        self.data = np.array([[0]*8, [1]*8, [1]*8, [1]*8])
        self.args = dict(n_sources=25, n_families=10, per_family=3, draws=501, seed=331)

    def test_equal_family_weight_and_matched_forms(self):
        args = self.data, ['x', 'y', 'y', 'y'], self.cols, self.forms, self.strata
        r = simulate(*args, **self.args)
        self.assertEqual(r, simulate(*args, **self.args))
        self.assertAlmostEqual(r['rates']['all']['mean'], .5, delta=.03)
        self.assertEqual(r['difference_ci'], [0, 0])
        self.assertEqual(r['raw_icc']['ci'], [1, 1])
        json.dumps(r, allow_nan=False)

    def test_weighted_absolute_agreement(self):
        rng = np.random.default_rng(34)
        counts = rng.multinomial(12, [.25]*4, size=17)
        x, z = rng.random((2, 17, 4))
        expected = [icc(np.repeat(np.column_stack((a, b)), w, axis=0))
                    for a, b, w in zip(x, z, counts, strict=True)]
        np.testing.assert_allclose(_icc(counts, x, z), expected, atol=1e-13)

    def test_degenerate_and_invalid(self):
        args = np.ones_like(self.data), ['x', 'y', 'z', 'w'], self.cols, self.forms, self.strata
        self.assertIsNone(simulate(*args, **self.args)['raw_icc']['ci'])
        with self.assertRaises(ValueError):
            grid(*args, sizes=[20], family_counts=[3], lineage_counts=[5], draws=4999, seed=1)
        with self.assertRaises(ValueError):
            simulate(np.full_like(self.data, 2), *args[1:], **self.args)
        self.cols[-1] = self.cols[0]
        with self.assertRaises(ValueError):
            simulate(*args, **self.args)

    def test_sources_independent_and_shared_across_models(self):
        args = np.tile([0, 1]*4, (4, 1)), ['x', 'y', 'z', 'w'], self.cols, self.forms, self.strata
        small = simulate(*args, **self.args)
        large = simulate(*args, **dict(self.args, n_sources=1000))
        self.assertGreater(small['rates']['all']['half_width'], .1)
        self.assertLess(large['rates']['all']['half_width'], .04)
        self.assertGreater(small['difference_ci'][1], .1)

    @unittest.skipUnless(os.environ.get('MUSICLIB_P0_ROOT'), 'requires archived cohort')
    def test_bound_archive(self):
        root = Path(os.environ['MUSICLIB_P0_ROOT'])
        y, roster, items = cohort(root/'regression-bd89faf/cohort330',
                                  root/'replay-a74fbff-ve40t_u2/primary/inputs.json')
        result = historical(y, [m['family'] for m in roster], [r['work'] for r in items],
                            [r['split'] for r in items], 5000)
        self.assertEqual(y.shape, (330, 120))
        self.assertEqual(result['successes'], 29156)
        self.assertAlmostEqual(result['rates']['half_width'], .095911, places=5)
