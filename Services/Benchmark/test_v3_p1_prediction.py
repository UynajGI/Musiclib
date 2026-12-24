import json
import unittest

import numpy as np
from scipy.special import expit

from Services.Benchmark.v3.irt import fit
from Services.Benchmark.v3.p1_prediction import run


class FamilyPredictionTest(unittest.TestCase):
    def setUp(self):
        self.families = ['a', 'x', 'b', 'c', 'y', 'a', 'z', 'b'] * 4
        self.heldout = ['x', 'y', 'z']
        self.sources = ['r', 't', 's', 't', 'r', 'u', 'v', 'w']
        self.forms = ['reference', 'target'] * 4
        self.held = np.isin(self.families, self.heldout)
        self.target = np.asarray(self.forms) == 'target'
        self.y = np.zeros((32, 8), dtype=int)
        self.y[~self.held] = np.arange(20)[:, None] >= np.arange(5, 13)
        self.args = dict(y=self.y, families=self.families, sources=self.sources, forms=self.forms,
                         heldout=self.heldout, draws=128, seed=47)

    def test_target_used_only_for_evaluation(self):
        initial = self.y.copy()
        report = run(**self.args)
        np.testing.assert_array_equal(self.y, initial)
        self.y[np.ix_(self.held, self.target)] = 1
        other = run(**self.args)
        for key in ('fits', 'baseline_rates', 'items', 'reference_items', 'target_items'):
            self.assertEqual(report[key], other[key])
        self.assertNotEqual(report['overall']['rasch']['log_loss'], other['overall']['rasch']['log_loss'])
        self.y[np.ix_(self.held, ~self.target)] = 1
        changed = run(**self.args)
        for model in ('rasch', '2pl'):
            old, new = other['fits'][model], changed['fits'][model]
            self.assertEqual(old['b'], new['b'])
            self.assertEqual(old['a'], new['a'])
            self.assertTrue(np.all(np.array(old['theta']) < new['theta']))

    def test_frozen_joint_fit_and_paired_metrics(self):
        self.y[self.held] = np.random.default_rng(9).integers(0, 2, size=(12, 8))
        report = run(**self.args)
        json.dumps(report, allow_nan=False)
        self.assertEqual(report['status'], 'historical_exploratory')
        self.assertFalse(report['formal'])
        self.assertEqual(report['calibration_rows'], np.flatnonzero(~self.held).tolist())
        self.assertEqual(report['heldout_rows'], np.flatnonzero(self.held).tolist())
        self.assertEqual(report['target_items'], [1, 3, 5, 7])
        self.assertEqual(set(report['by_family']), set(self.heldout))
        train = self.y[~self.held]
        reference = self.y[self.held].astype(float)
        reference[:, self.target] = np.nan
        actual = self.y[self.held][:, self.target]
        rates = train[:, self.target].mean(0)
        np.testing.assert_allclose(report['baseline_rates'], rates)
        probs = {'baseline': np.broadcast_to(rates, actual.shape)}
        for model in ('rasch', '2pl'):
            est = fit(train, model)
            theta, _, _ = est.ability(reference)
            probs[model] = expit((theta[:, None] - est.b[self.target]) * est.a[self.target])
            row = report['fits'][model]
            np.testing.assert_allclose(row['theta'], theta)
            np.testing.assert_allclose(row['probabilities'], probs[model])
            self.assertEqual(row['converged'], est.converged)
            self.assertEqual(row['boundary'], est.boundary.tolist())
        groups = {'all': report['overall'], **report['by_family']}
        for name, group in groups.items():
            rows = slice(None) if name == 'all' else np.asarray(self.families)[self.held] == name
            y = actual[rows]
            for model, p in probs.items():
                metric = group[model]
                v = np.clip(p[rows], 1e-9, 1 - 1e-9)
                self.assertAlmostEqual(metric['log_loss'], -np.log(np.where(y, v, 1 - v)).mean())
                self.assertAlmostEqual(metric['brier'], np.mean((y - p[rows]) ** 2))
                bins = np.minimum(9, (10 * p[rows]).astype(int))
                ece = sum(abs((p[rows] - y)[bins == k].sum()) for k in range(10)) / y.size
                self.assertAlmostEqual(metric['ece'], ece)
            for key, left, right in [('rasch', 'rasch', 'baseline'), ('2pl', '2pl', 'baseline'),
                                     ('2pl_vs_rasch', '2pl', 'rasch')]:
                delta = group['delta'][key]
                self.assertAlmostEqual(delta['mean'], group[left]['log_loss'] - group[right]['log_loss'])
                self.assertEqual(delta['n'], y.size)
                self.assertEqual(delta['sources'], 3)
                self.assertEqual(delta['families'], 3 if name == 'all' else 1)
                self.assertEqual(delta['runs'], 128)
                self.assertEqual(len(delta['ci']), 2)
                if name != 'all':
                    self.assertIn('single_family', delta['reasons'])

    def test_exclusions_and_boundary(self):
        self.y[~self.held] = np.arange(20)[:, None] >= 10
        self.y[:, 1] = 0
        self.y[:, 2] = 1
        self.y[:, 7] = 1 - self.y[:, 7]
        report = run(**self.args)
        self.assertEqual(report['target_items'], [3, 5])
        self.assertEqual(report['reference_items'], [0, 4, 6])
        self.assertEqual(report['items'][1]['exclusion_reason'], 'all_incorrect')
        self.assertEqual(report['items'][2]['exclusion_reason'], 'all_correct')
        self.assertEqual(report['items'][7]['exclusion_reason'], 'nonpositive_rest_correlation')
        self.assertEqual(report['exclusion_counts']['reference'], {'all_correct': 1})
        self.assertEqual(report['exclusion_counts']['target'], {'all_incorrect': 1, 'nonpositive_rest_correlation': 1})
        for model in ('baseline', 'rasch', '2pl'):
            self.assertEqual(sum(b['n'] for b in report['overall'][model]['bins']), 24)
        self.assertTrue(any(report['fits']['2pl']['boundary']))
        self.assertFalse(report['fits']['2pl']['stable'])
        self.y[np.ix_(~self.held, self.target)] = 0
        self.y[np.ix_(self.held, self.target)] = 1
        insufficient = run(**self.args)
        self.assertEqual(insufficient['status'], 'insufficient')
        self.assertIsNone(insufficient['overall'])
        self.assertFalse(insufficient['formal'])

    def test_invalid_design(self):
        for changes in (dict(heldout=[]), dict(heldout=['x', 'x']), dict(heldout=['missing']),
                        dict(heldout=sorted(set(self.families))), dict(heldout='x'),
                        dict(families=self.families[:-1]), dict(families=[''] + self.families[1:]),
                        dict(sources=['t'] + self.sources[1:]), dict(sources=self.sources[:-1]),
                        dict(forms=['target'] * 8), dict(forms=['other'] + self.forms[1:]),
                        dict(y=self.y.ravel()), dict(y=self.y + 1), dict(y=np.full(self.y.shape, np.nan)),
                        dict(draws=1), dict(draws=True), dict(seed=-1)):
            with self.subTest(changes=list(changes)), self.assertRaises(ValueError):
                run(**(self.args | changes))
