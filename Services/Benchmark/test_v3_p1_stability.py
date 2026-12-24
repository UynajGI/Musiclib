import json
import unittest

import numpy as np
from scipy.special import expit

from Services.Benchmark.v3.p1_stability import split_calibration


class StabilityTest(unittest.TestCase):
    def setUp(self):
        rng = np.random.default_rng(17)
        self.y = rng.binomial(1, expit(rng.standard_normal((800, 1))-np.linspace(-1, 1, 24)))
        self.families = ['a', 'b', 'c', 'd']*200
        self.forms = ['reference', 'target']*12

    def test_repeat_cannot_change_anchor_selection(self):
        result = split_calibration(self.y, self.families, self.forms, count=6, seed=35)
        self.assertFalse(set(result['selection_rows']) & set(result['repeat_rows']))
        self.assertEqual(len(set(result['selection_rows']+result['repeat_rows'])), 800)
        original = result['models']['rasch']
        self.assertEqual(len(original['anchors']), 6)
        self.assertTrue(all(self.forms[j] == 'reference' for j in original['anchors']))
        self.assertIsNotNone(original['link'])
        changed = self.y.copy()
        j = original['anchors'][0]
        changed[result['repeat_rows'], j] = 1
        other = split_calibration(changed, self.families, self.forms, count=6, seed=35)
        for model, r in result['models'].items():
            self.assertEqual(r['anchors'], other['models'][model]['anchors'])
        bad = other['models']['rasch']
        self.assertEqual(bad['unavailable'], [j])
        self.assertIsNone(bad['link'])
        json.dumps(other, allow_nan=False)

    def test_extreme_and_insufficient(self):
        result = split_calibration(np.zeros_like(self.y), self.families, self.forms, count=6, seed=1)
        self.assertTrue(all(m['link'] is None for m in result['models'].values()))
        with self.assertRaises(ValueError):
            split_calibration(self.y, self.families, self.forms, count=2, seed=1)
        with self.assertRaises(ValueError):
            split_calibration(self.y, ['e']+self.families[1:], self.forms, count=4, seed=1)
