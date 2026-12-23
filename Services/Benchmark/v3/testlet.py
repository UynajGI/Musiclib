from dataclasses import dataclass

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit, logsumexp

from .irt import binary, quadrature


@dataclass
class FixedPrediction:
    probability: np.ndarray
    theta: np.ndarray
    conditional_sd: np.ndarray
    observed: np.ndarray


@dataclass
class Fit:
    b: np.ndarray
    sigma: np.ndarray
    groups: tuple
    group_labels: tuple
    nodes: int
    log_likelihood: float
    converged: bool
    iterations: int
    message: str
    b_boundary: np.ndarray
    sigma_boundary: np.ndarray

    def predict_fixed(self, y, reference):
        return predict_fixed(y, reference, self.groups, self.b, self.sigma, self.nodes)

    def information(self):
        grid = np.arange(-2, 2.01, .25)
        groups = np.empty((len(grid), len(self.group_labels)))
        for j, (label, scale) in enumerate(zip(self.group_labels, self.sigma, strict=True)):
            items = [i for i, group in enumerate(self.groups) if group == label]
            groups[:, j] = _group_information(grid, self.b[items], scale, self.nodes)
        total = groups.sum(1)
        se = total**-.5
        zones = [grid < -.75, abs(grid) <= .75, grid > .75]
        fractions = [float(np.mean(se[mask] <= .5)) for mask in zones]
        return dict(grid=grid.tolist(), groups=groups.tolist(), total=total.tolist(), se=se.tolist(),
                    zone_fractions=fractions, adequate=min(fractions) >= .8)


def _score_distribution(h, b):
    # Conditional on the Rasch total, the response pattern is independent of h.
    p = expit(h[:, None] - b)
    mass = np.zeros((len(h), len(b)+1))
    mass[:, 0] = 1.
    for j, chance in enumerate(p.T, 1):
        q = chance[:, None]
        mass[:, 1:j+1] = mass[:, 1:j+1]*(1-q) + mass[:, :j]*q
        mass[:, 0] *= 1-chance
    return mass, mass * (np.arange(len(b)+1) - p.sum(1, keepdims=True))


def _group_information(grid, b, scale, nodes):
    if scale == 0.:
        p = expit(grid[:, None] - b)
        return (p * (1-p)).sum(1)
    if scale < min(1., 3./np.sqrt(len(b))):
        z, lw = quadrature(nodes)
        h = (grid[:, None] + scale*z).ravel()
        mass, slope = (np.exp(lw) @ table.reshape(len(grid), len(z), -1)
                       for table in _score_distribution(h, b))
    else:
        step = min(.1, 1./np.sqrt(len(b)))
        radius = int(np.ceil((grid[-1] + 10*scale)/step))
        h = step*np.arange(-radius, radius+1)
        squared = ((h - grid[:, None])/scale)**2
        kernel = np.exp(-.5*squared) * (step/(scale*np.sqrt(2*np.pi)))
        mass, slope = (kernel @ table for table in _score_distribution(h, b))
    return np.divide(slope**2, mass, out=np.zeros_like(mass), where=mass > 0).sum(1)


def _patterns(x, m, groups):
    if isinstance(groups, (str, bytes)) or len(groups) != x.shape[1]:
        raise ValueError('one testlet label per item required')
    columns = {}
    for j, label in enumerate(groups):
        if not ((isinstance(label, str) and label.strip()) or type(label) is int or isinstance(label, np.integer)):
            raise ValueError('testlet labels must be nonempty strings or integers')
        columns.setdefault(label, []).append(j)
    blocks = []
    for items in columns.values():
        # Responses with the same local pattern share the conditional testlet posterior.
        pattern, inverse = np.unique(x[:, items] + m[:, items], axis=0, return_inverse=True)
        blocks.append((items, inverse.ravel(), (pattern == 2).astype(float), (pattern > 0).astype(float)))
    return tuple(columns), blocks


class _Hermite:
    def __init__(self, b, scale, x, m, z, lw):
        self.z = z
        latent = z[:, None] + scale*z[None, :]
        logits = latent.reshape(-1, 1) - b
        joint = (x @ logits.T - m @ np.logaddexp(0, logits).T).reshape(len(x), len(z), len(z)) + lw
        self.log_mass = logsumexp(joint, axis=2)
        self.inner = np.exp(joint - self.log_mass[:, :, None])
        self.probability = expit(logits)

    def gradient(self, totals, x, m):
        joint = (self.inner * totals[:, :, None]).reshape(len(x), -1)
        residual = joint.T @ x - (joint.T @ m) * self.probability
        return residual.sum(0), -(residual.sum(1).reshape(-1, len(self.z)).sum(0) @ self.z)

    def predict(self, weights, inverse):
        prob = self.probability.reshape(len(self.z), len(self.z), -1)
        conditional = np.einsum('htu,tuj->htj', self.inner, prob)
        return np.einsum('nt,ntj->nj', weights, conditional[inverse])


class _Convolution:
    def __init__(self, b, scale, x, m, z):
        # A common h grid resolves narrow response likelihoods even when sigma spreads the Hermite nodes apart.
        step = min(.1, 1./np.sqrt(len(b)))
        radius = int(np.ceil((z[-1] + 10*scale)/step))
        h = step*np.arange(-radius, radius+1)
        logits = h[:, None] - b
        self.probability = expit(logits)
        log_likelihood = x @ logits.T - m @ np.logaddexp(0, logits).T
        peak = log_likelihood.max(1, keepdims=True)
        self.likelihood = np.exp(log_likelihood - peak)
        squared = ((h - z[:, None])/scale)**2
        self.kernel = np.exp(-.5*squared) * (step/(scale*np.sqrt(2*np.pi)))
        self.derivative = self.kernel * ((squared - 1.)/scale)
        self.mass = np.maximum(self.likelihood @ self.kernel.T, np.finfo(float).tiny)
        self.log_mass = np.log(self.mass) + peak

    def gradient(self, totals, x, m):
        factors = totals / self.mass
        joint = (factors @ self.kernel) * self.likelihood
        residual = joint.T @ x - (joint.T @ m) * self.probability
        scale = -np.sum((factors @ self.derivative) * self.likelihood)
        return residual.sum(0), scale

    def predict(self, weights, inverse):
        joint = ((weights / self.mass[inverse]) @ self.kernel) * self.likelihood[inverse]
        return joint @ self.probability


def _integrate(b, sigma, blocks, z, lw):
    n = len(blocks[0][1])
    outer = np.broadcast_to(lw, (n, len(z))).copy()
    local = []
    for (items, inverse, x, m), scale in zip(blocks, sigma, strict=True):
        if scale < min(1., 3./np.sqrt(len(items))):
            block = _Hermite(b[items], scale, x, m, z, lw)
        else:
            block = _Convolution(b[items], scale, x, m, z)
        outer += block.log_mass[inverse]
        local.append(block)
    ll = logsumexp(outer, axis=1)
    return ll, np.exp(outer - ll[:, None]), local


def _objective(params, p, blocks, z, lw):
    ll, weights, local = _integrate(params[:p], params[p:], blocks, z, lw)
    gradient = np.empty_like(params)
    for g, ((items, inverse, x, m), block) in enumerate(zip(blocks, local, strict=True)):
        totals = np.zeros_like(block.log_mass)
        np.add.at(totals, inverse, weights)
        gradient[items], gradient[p+g] = block.gradient(totals, x, m)
    return -float(ll.sum()), gradient


def objective(params, y, groups, nodes):
    x, m = binary(y)
    _, blocks = _patterns(x, m, groups)
    params = np.asarray(params, dtype=float)
    p = x.shape[1]
    if params.shape != (p+len(blocks),) or not np.isfinite(params).all() or np.any(params[p:] < 0):
        raise ValueError('expected finite item difficulties followed by nonnegative testlet scales')
    return _objective(params, p, blocks, *quadrature(nodes))


def predict_fixed(y, reference, groups, b, sigma, nodes):
    x, m = binary(y)
    reference = np.asarray(reference)
    if reference.dtype != bool or reference.shape != (x.shape[1],):
        raise ValueError('reference must be a boolean item mask')
    x[:, ~reference] = m[:, ~reference] = 0.
    _, blocks = _patterns(x, m, groups)
    b, sigma = np.asarray(b, dtype=float), np.asarray(sigma, dtype=float)
    if (b.shape != (x.shape[1],) or sigma.shape != (len(blocks),) or not np.isfinite(b).all()
            or not np.isfinite(sigma).all() or np.any(sigma < 0)):
        raise ValueError('invalid fixed item or testlet parameters')
    z, lw = quadrature(nodes)
    _, weights, local = _integrate(b, sigma, blocks, z, lw)
    probability = np.empty_like(x)
    for (items, inverse, _, _), block in zip(blocks, local, strict=True):
        probability[:, items] = block.predict(weights, inverse)
    theta = weights @ z
    sd = np.sqrt((weights * (z - theta[:, None])**2).sum(1))
    observed = m.sum(1).astype(int)
    theta[observed == 0], sd[observed == 0] = 0., 1.
    return FixedPrediction(probability, theta, sd, observed)


def fit(y, groups, nodes=61):
    x, m = binary(y)
    labels, blocks = _patterns(x, m, groups)
    if len(labels) < 2:
        raise ValueError('calibration requires multiple testlets')
    if any(not np.any(mask.sum(1) >= 2) for _, _, _, mask in blocks):
        raise ValueError('each testlet needs jointly observed items for calibration')
    n, s = m.sum(0), x.sum(0)
    if np.any((s == 0) | (s == n)):
        raise ValueError('remove and report extreme and missing items before calibration')
    p = len(n)
    # The score for a scale vanishes at zero by symmetry.
    initial = np.r_[np.log((n-s+.5)/(s+.5)), np.full(len(labels), .5)]
    bounds = [(-6., 6.)]*p + [(0., 6.)]*len(labels)
    result = minimize(_objective, initial, args=(p, blocks, *quadrature(nodes)), method='L-BFGS-B',
                      jac=True, bounds=bounds, options={'ftol': 1e-11, 'gtol': 1e-6, 'maxiter': 500})
    b, sigma = result.x[:p], result.x[p:]
    return Fit(b, sigma, tuple(groups), labels, nodes, -float(result.fun), bool(result.success), int(result.nit),
               str(result.message), abs(b) >= 6.-1e-5, (sigma <= 1e-5) | (sigma >= 6.-1e-5))
