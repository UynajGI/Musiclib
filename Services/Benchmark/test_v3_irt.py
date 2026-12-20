import unittest

import numpy as np
from scipy.integrate import quad
from scipy.special import expit

from Services.Benchmark.v3.irt import binary, empirical, fit, objective, quadrature
from Services.Benchmark.v3.simulate import generate, summarize, trial


class IrtTest(unittest.TestCase):
    def test_independent_uncertainty(self):
        from Services.Benchmark.v3.numerical import compare
        for model in ("rasch", "2pl"):
            for scenario in ("normal", "missing"):
                with self.subTest(model=model, scenario=scenario):
                    report = compare(model, scenario)
                    self.assertTrue(report["passed"], report)

    def test_independent_integration_and_gradient(self):
        x, m = binary([[1, 0, np.nan], [1, 1, 1], [0, 0, 1]])
        z, lw = quadrature(81)
        u = np.array([.2, -.9, 1., -.2, .1, .25])
        f = lambda v: objective(v, x, m, z, lw, np.zeros(6))
        value, gradient = f(u)
        exact = 0.
        for row, mask in zip(x, m):
            def density(t):
                prob = expit((t-u[:3])*np.exp(u[3:]))
                return np.prod(np.where(row, prob, 1-prob)**mask)*np.exp(-t*t/2)/np.sqrt(2*np.pi)
            exact -= np.log(quad(density, -10, 10)[0])
        self.assertAlmostEqual(value, exact, places=8)
        numeric = [(f(u+d)[0]-f(u-d)[0])/2e-5 for d in np.eye(6)*1e-5]
        np.testing.assert_allclose(gradient, numeric, atol=1e-7)

    def test_recovery(self):
        for model in ('rasch', '2pl'):
            y, theta, b, _ = generate(91, 500, 40, model, 'missing')
            est = fit(y, model)
            self.assertTrue(est.converged)
            self.assertIsNotNone(est.covariance)
            t, fixed, total = est.ability(y)
            self.assertTrue(np.all(total >= fixed))
            self.assertGreater(np.corrcoef(t, theta)[0, 1], .8)
            self.assertLess(np.sqrt(np.mean((b-est.b)**2)), .45)
            self.assertEqual(len(est.information()['grid']), 17)
            self.assertTrue(np.isnan(est.ability([[np.nan]*len(b)])[0][0]))
            summary = summarize([trial((0, 60, 12, model, 'normal', 31))], model, 'normal')
            self.assertFalse(summary['recovery'])

    def test_exclusions(self):
        y = [[1, 0, 0, 1, np.nan], [1, 0, 1, 0, np.nan]]
        self.assertEqual([r['category'] for r in empirical(y)],
                         ['basic', 'challenge', 'review', 'review', 'missing'])
        with self.assertRaises(ValueError):
            fit(y, '2pl')
        with self.assertRaises(ValueError):
            binary([[0, 2]])
