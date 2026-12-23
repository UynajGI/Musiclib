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


def _integrate(b, sigma, blocks, z, lw):
    n = len(blocks[0][1])
    outer = np.broadcast_to(lw, (n, len(z))).copy()
    local = []
    for (items, inverse, x, m), scale in zip(blocks, sigma, strict=True):
        latent = z[:, None] + scale*z[None, :]
        logits = latent.reshape(-1, 1) - b[items]
        joint = (x @ logits.T - m @ np.logaddexp(0, logits).T).reshape(len(x), len(z), len(z)) + lw
        marginal = logsumexp(joint, axis=2)
        outer += marginal[inverse]
        local.append((np.exp(joint - marginal[:, :, None]), expit(logits)))
    ll = logsumexp(outer, axis=1)
    return ll, np.exp(outer - ll[:, None]), local


def _objective(params, p, blocks, z, lw):
    ll, weights, local = _integrate(params[:p], params[p:], blocks, z, lw)
    gradient = np.empty_like(params)
    for g, ((items, inverse, x, m), (inner, probability)) in enumerate(zip(blocks, local, strict=True)):
        totals = np.zeros(inner.shape[:2])
        np.add.at(totals, inverse, weights)
        joint = (inner * totals[:, :, None]).reshape(len(x), -1)
        residual = joint.T @ x - (joint.T @ m) * probability
        gradient[items] = residual.sum(0)
        gradient[p+g] = -(residual.sum(1).reshape(len(z), len(z)).sum(0) @ z)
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
    for (items, inverse, _, _), (inner, prob) in zip(blocks, local, strict=True):
        conditional = np.einsum('htu,tuj->htj', inner, prob.reshape(len(z), len(z), -1))
        probability[:, items] = np.einsum('nt,ntj->nj', weights, conditional[inverse])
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
