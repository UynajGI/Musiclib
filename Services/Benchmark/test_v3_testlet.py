import unittest
from dataclasses import replace

import numpy as np
from scipy.integrate import quad_vec
from scipy.special import expit

from Services.Benchmark.v3 import irt, testlet


class TestletTest(unittest.TestCase):
    def test_zero_variance_matches_rasch(self):
        y = [[1, 0, np.nan, 1], [0, 1, 0, 0], [1, 0, 0, 1]]
        groups = ['b', 'a', 'b', 'a']
        b = np.array([.3, -.6, 1.2, -.9])
        x, m = irt.binary(y)
        z, lw = irt.quadrature(61)
        value, grad = irt.objective(b, x, m, z, lw, np.zeros(4))
        actual, score = testlet.objective(np.r_[b, 0., 0.], y, groups, 61)
        self.assertAlmostEqual(actual, value, places=12)
        np.testing.assert_allclose(score, np.r_[grad, 0., 0.], atol=1e-12)
        logits, weights, _ = irt.posterior(x, m, z, lw, b, np.ones(4))
        pred = testlet.predict_fixed(y, [True]*4, groups, b, [0., 0.], 61)
        np.testing.assert_allclose(pred.probability, weights @ expit(logits), atol=1e-12)
        np.testing.assert_allclose(pred.theta, weights @ z, atol=1e-12)
        np.testing.assert_allclose(pred.conditional_sd**2, weights @ (z**2) - pred.theta**2, atol=1e-12)

    def test_information_matches_rasch_and_updates_zones(self):
        y = np.tile([[0, 0, 1, 1], [1, 1, 0, 0]], (1, 12))
        rasch = irt.fit(y, 'rasch')
        model = testlet.fit(y, ['b', 'a']*24)
        baseline = replace(model, b=rasch.b, sigma=np.zeros(2)).information()
        expected = rasch.information()
        self.assertEqual(baseline['grid'], expected['grid'])
        self.assertEqual(np.shape(baseline['groups']), (17, 2))
        for key in ('total', 'se', 'zone_fractions'):
            np.testing.assert_allclose(baseline[key], expected[key], rtol=0., atol=1e-13)
        self.assertTrue(baseline['adequate'])
        dependent = replace(model, b=rasch.b, sigma=np.array([4.98, 0.])).information()
        self.assertEqual(dependent['zone_fractions'], [.4, 1., .4])
        self.assertFalse(dependent['adequate'])
        groups = np.asarray(dependent['groups'])
        np.testing.assert_allclose(groups[:, 1], np.asarray(baseline['groups'])[:, 1], atol=1e-13)
        np.testing.assert_allclose(groups.sum(1), dependent['total'], atol=1e-13)
        np.testing.assert_allclose(groups.sum(1)**-.5, dependent['se'], atol=1e-13)

    def test_group_information_against_integrated_patterns(self):
        y = np.indices((2,)*6).reshape(6, -1).T
        model = testlet.fit(y, [9, 2]*3)
        b = np.array([.3, -.8, 1.5, -.9, -.1, 1.2])
        sigma = np.array([4.98, .65])
        result = replace(model, b=b, sigma=sigma).information()
        grid = np.asarray(result['grid'])
        groups = np.asarray(result['groups'])
        self.assertTrue(np.all((groups > 0.) & (groups <= sigma**-2)))
        patterns = np.indices((2,)*3).reshape(3, -1).T
        for j, scale in enumerate(sigma):
            def integrand(u):
                p = expit(grid[:, None] + scale*u - b[j::2])
                mass = np.where(patterns[:, None, :], p, 1-p).prod(2)
                density = np.exp(-.5*u**2)/np.sqrt(2*np.pi)
                return density*np.stack((mass, mass*u/scale))

            integral, _ = quad_vec(integrand, -np.inf, np.inf, epsabs=1e-13, epsrel=1e-12)
            mass, slope = integral
            np.testing.assert_allclose(groups[:, j], (slope**2/mass).sum(0), atol=1e-11, rtol=0.)

    def test_full_cartesian_integral(self):
        z, lw = irt.quadrature(15)
        t, u, v = np.array(np.meshgrid(z, z, z)).reshape(3, -1)
        prior = np.exp(np.array(np.meshgrid(lw, lw, lw)).sum(0).ravel())
        b = np.array([.7, -.2, -.4, .8])
        groups = [7, 3, 7, 3]
        sigma = [.4, .6]
        a, c = t + sigma[0]*u, t + sigma[1]*v
        p = expit(np.column_stack((a, c, a, c)) - b)
        y = np.array([[1, 0, np.nan, 1], [0, 1, np.nan, 0], [1, 0, np.nan, 1]])
        value, _ = testlet.objective(np.r_[b, sigma], y, groups, 15)
        pred = testlet.predict_fixed(y, [True, True, False, True], groups, b, sigma, 15)
        expected = 0.
        for i, row in enumerate(y):
            joint = prior * np.prod(np.where(np.isnan(row), 1., np.where(row, p, 1-p)), axis=1)
            expected -= np.log(joint.sum())
            weights = joint / joint.sum()
            np.testing.assert_allclose(pred.probability[i], weights @ p, atol=1e-12)
            self.assertAlmostEqual(pred.theta[i], weights @ t, places=12)
            self.assertAlmostEqual(pred.conditional_sd[i]**2, weights @ (t - weights @ t)**2, places=12)
        self.assertAlmostEqual(value, expected, places=12)

    def test_gradient(self):
        y = [[0, 1, 1, 1], [np.nan, 0, 1, 0], [1, 1, 1, 1], [0, 1, 1, 1]]
        groups = [2, 1, 2, 1]
        for scale in (.7, 4.98):
            params = np.array([.8, -.2, .6, -1., .3, scale])
            _, gradient = testlet.objective(params, y, groups, 31)
            numeric = [(testlet.objective(params+d, y, groups, 31)[0]
                        - testlet.objective(params-d, y, groups, 31)[0])/2e-5 for d in np.eye(len(params))*1e-5]
            np.testing.assert_allclose(gradient, numeric, atol=1e-7)

    def test_large_scale_against_collapsed_normal(self):
        row = np.array([1, 0, 1, 1, 0, 1, 1, 0, 1, 0, np.nan])
        b = np.linspace(-1.5, 1.5, len(row))
        sigma = 4.98
        variance = 1. + sigma**2
        observed = np.isfinite(row)
        groups = ['a']*len(row)

        def integrand(h):
            p = expit(h-b)
            likelihood = np.prod(np.where(row, p, 1-p)[observed])
            density = np.exp(-.5*h**2/variance)/np.sqrt(2*np.pi*variance)
            theta = h/variance
            score = (h**2/variance-1.)*sigma/variance
            return density * likelihood * np.r_[1., theta, theta**2 + sigma**2/variance, score, p]

        integral, _ = quad_vec(integrand, -np.inf, np.inf, epsabs=1e-15, epsrel=1e-12)
        mass = integral[0]
        theta, second, score = integral[1:4]/mass
        probability = integral[4:]/mass
        for nodes in (61, 91, 151):
            with self.subTest(nodes=nodes):
                value, grad = testlet.objective(np.r_[b, sigma], [row], groups, nodes)
                self.assertAlmostEqual(value, -np.log(mass), places=10)
                np.testing.assert_allclose(grad[:-1], np.where(observed, row - probability, 0.), atol=1e-10)
                self.assertAlmostEqual(grad[-1], -score, places=10)
                pred = testlet.predict_fixed([row], observed, groups, b, [sigma], nodes)
                self.assertAlmostEqual(pred.theta[0], theta, places=10)
                self.assertAlmostEqual(pred.conditional_sd[0]**2, second-theta**2, places=10)
                np.testing.assert_allclose(pred.probability[0], probability, rtol=0., atol=1e-10)

    def test_large_scale_fit_stable_across_orders(self):
        rng = np.random.default_rng(417)
        theta = rng.normal(size=(2400, 1))
        effects = rng.normal(size=(len(theta), 2))*[4.98, 1.5]
        b = np.tile(np.linspace(-1., 1., 4), 2)
        y = rng.binomial(1, expit(theta + np.repeat(effects, 4, axis=1) - b))
        groups = np.repeat([3, 1], 4)
        low, high = (testlet.fit(y, groups, nodes) for nodes in (61, 91))
        self.assertTrue(low.converged and high.converged, (low.message, high.message))
        self.assertAlmostEqual(low.sigma[0], 4.98, delta=.8)
        np.testing.assert_allclose(low.sigma, high.sigma, atol=1e-4)
        np.testing.assert_allclose(low.b, high.b, atol=1e-4)

    def test_targets_hidden_and_prior_without_reference_answers(self):
        y = np.array([[1., 0., 1.], [1., 1., 0.], [np.nan, 1., 0.], [np.nan]*3])
        pred = testlet.predict_fixed(y, [True, False, False], ['a', 'a', 'b'], [0.]*3, [.8, .8], 61)
        np.testing.assert_array_equal(pred.observed, [1, 1, 0, 0])
        np.testing.assert_array_equal(pred.probability[0], pred.probability[1])
        self.assertGreater(pred.probability[0, 1], pred.probability[0, 2])
        np.testing.assert_allclose(pred.probability[2:], .5, atol=1e-12)
        np.testing.assert_array_equal(pred.theta[2:], [0., 0.])
        np.testing.assert_array_equal(pred.conditional_sd[2:], [1., 1.])
        np.testing.assert_array_equal(y[:, 1], [0., 1., 1., np.nan])

    def test_calibration_requires_replication(self):
        y = [[1, 0, 0, np.nan], [0, 1, 1, np.nan], [0, 1, np.nan, 1], [1, 0, np.nan, 0]]
        for groups in ([1]*4, [1, 1, 2, 2], [1, 1, 1, 2]):
            with self.subTest(groups=groups), self.assertRaises(ValueError):
                testlet.fit(y, groups)
        pred = testlet.predict_fixed(y, [True]*4, [1]*4, [0.]*4, [.5], 31)
        self.assertTrue(np.isfinite(pred.probability).all())
        with self.assertRaises(ValueError):
            testlet.fit([[1, 1, 1, 0], [1, 0, 0, 1]], [1, 1, 2, 2])
        with self.assertRaises(ValueError):
            testlet.predict_fixed(y, [0]*4, [1]*4, [0.]*4, [.5], 31)
        with self.assertRaises(ValueError):
            testlet.objective([0.]*4 + [-.1], y, [1]*4, 31)

    def test_marginal_fit_and_fixed_prediction(self):
        rng = np.random.default_rng(730)
        n = 1200
        b = np.linspace(-1., 1., 6)
        sigma = np.array([1.4, .8])
        groups = ['b', 'a']*3
        theta = rng.normal(size=(n, 1))
        effects = rng.normal(size=(n, 2))*sigma
        y = rng.binomial(1, expit(theta + np.tile(effects, (1, 3)) - b))
        result = testlet.fit(y, groups)
        self.assertTrue(result.converged, result.message)
        self.assertEqual(result.nodes, 61)
        self.assertEqual(result.group_labels, ('b', 'a'))
        self.assertFalse(result.b_boundary.any() or result.sigma_boundary.any())
        np.testing.assert_allclose(result.b, b, atol=.35)
        np.testing.assert_allclose(result.sigma, sigma, atol=.45)
        value, gradient = testlet.objective(np.r_[result.b, result.sigma], y, groups, 61)
        self.assertAlmostEqual(result.log_likelihood, -value, places=8)
        self.assertLess(abs(gradient).max(), .02)
        pred = result.predict_fixed(y, [True, True, True, True, False, False])
        self.assertGreater(np.corrcoef(pred.theta, theta[:, 0])[0, 1], .4)
