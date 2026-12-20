from dataclasses import dataclass

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit, logsumexp, roots_hermitenorm


def binary(y):
    y = np.asarray(y, dtype=float)
    if y.ndim != 2 or not min(y.shape) or not np.all(np.isnan(y) | (y == 0) | (y == 1)):
        raise ValueError('expected a nonempty binary matrix with NaN for missing responses')
    return np.nan_to_num(y), np.isfinite(y).astype(float)


def empirical(y):
    x, m = binary(y)
    result = []
    for j in range(x.shape[1]):
        n = int(m[:, j].sum())
        s = int(x[:, j].sum())
        others = m.sum(1) - m[:, j]
        use = (m[:, j] == 1) & (others > 0)
        rest = (x.sum(1) - x[:, j])[use] / others[use]
        outcome = x[use, j]
        corr = None
        if len(rest) > 1 and np.ptp(rest) and np.ptp(outcome):
            corr = float(np.corrcoef(outcome, rest)[0, 1])
        curve = []
        for k in range(5):
            group = outcome[np.minimum((rest * 5).astype(int), 4) == k]
            curve.append({'n': len(group), 'rate': float(group.mean()) if len(group) else None})
        category = ('missing' if not n else 'basic' if n == s else 'challenge' if not s
                    else 'review' if corr is None or corr <= 0 else 'candidate')
        result.append(dict(n=n, correct=s, missing=len(x)-n, rest_correlation=corr,
                           empirical_curve=curve, category=category))
    return result


def quadrature(nodes):
    if nodes < 11 or nodes > 301:
        raise ValueError('quadrature order outside [11,301]')
    z, w = roots_hermitenorm(nodes)
    return z, np.log(w / w.sum())


def posterior(x, m, z, lw, b, a):
    logits = (z[:, None] - b) * a
    joint = x @ logits.T - m @ np.logaddexp(0, logits).T + lw
    marginal = logsumexp(joint, axis=1)
    return logits, np.exp(joint - marginal[:, None]), marginal


def objective(params, x, m, z, lw, penalty):
    p = x.shape[1]
    b, loga = params[:p], params[p:]
    a = np.exp(loga) if len(loga) else np.ones(p)
    logits, weights, ll = posterior(x, m, z, lw, b, a)
    residual = weights.T @ x - (weights.T @ m) * expit(logits)
    grad = -a * residual.sum(0)
    if len(loga):
        grad = np.r_[grad, (logits * residual).sum(0)]
    return -ll.sum() + penalty @ (params**2) / 2, -grad + penalty * params


def observed_covariance(x, m, z, lw, b, a, penalty):
    # Louis' identity retains correlations between the fitted item parameters.
    logits, weights, _ = posterior(x, m, z, lw, b, a)
    p = len(b)
    free = len(penalty) > p
    h = np.diag(penalty)
    score = np.zeros((len(x), len(h)))
    j = np.arange(p)
    for t, w in zip(logits, weights.T):
        prob = expit(t)
        residual = x - m * prob
        variance = (w @ m) * prob * (1 - prob)
        h[j, j] += variance * a**2
        g = -residual * a
        if free:
            r = w @ residual
            h[j+p, j+p] += variance*t**2 - r*t
            h[j+p, j] += a * (r - variance*t)
            h[j, j+p] += a * (r - variance*t)
            g = np.column_stack((g, residual*t))
        weighted = w[:, None] * g
        score += weighted
        h -= g.T @ weighted
    h += score.T @ score
    try:
        factor = np.linalg.cholesky((h+h.T)/2)
        inverse = np.linalg.solve(factor, np.eye(len(h)))
        return inverse.T @ inverse
    except np.linalg.LinAlgError:
        return None


@dataclass
class Fit:
    model: str
    b: np.ndarray
    a: np.ndarray
    covariance: np.ndarray | None
    converged: bool
    iterations: int
    boundary: np.ndarray
    nodes: int
    penalty: np.ndarray
    message: str

    def leave_one_out(self, y):
        x, m = binary(y)
        z, lw = quadrature(self.nodes)
        logits = (z[:, None]-self.b)*self.a
        softplus = np.logaddexp(0, logits)
        full = x @ logits.T - m @ softplus.T + lw
        result = np.empty_like(x)
        for j in range(x.shape[1]):
            rest = full - x[:, j:j+1]*logits[:, j] + m[:, j:j+1]*softplus[:, j]
            posterior_mass = np.exp(rest-logsumexp(rest, axis=1, keepdims=True))
            result[:, j] = posterior_mass @ z
        result[m.sum(1)[:, None] == m] = np.nan
        return result

    def ability(self, y):
        x, m = binary(y)
        if m.shape[1] != len(self.b):
            raise ValueError('item count mismatch')
        z, lw = quadrature(self.nodes)
        logits, weights, _ = posterior(x, m, z, lw, self.b, self.a)
        theta = weights @ z
        centered = z - theta[:, None]
        variance = np.sum(weights * centered**2, axis=1)
        conditional = np.sqrt(variance)
        if self.covariance is None:
            variance[:] = np.nan
        else:
            delta = weights * centered
            prob = expit(logits)
            gradient = self.a * m * (delta @ prob)
            if self.model == '2pl':
                gradient = np.column_stack((gradient, x*(delta @ logits) - m*(delta @ (prob*logits))))
            variance += ((gradient @ self.covariance) * gradient).sum(1)
        empty = m.sum(1) == 0
        theta[empty] = conditional[empty] = variance[empty] = np.nan
        return theta, conditional, np.sqrt(variance)

    def information(self):
        grid = np.arange(-2, 2.01, .25)
        prob = expit((grid[:, None] - self.b) * self.a)
        items = self.a**2 * prob * (1-prob)
        total = items.sum(1)
        se = total**-.5
        zones = [grid < -.75, abs(grid) <= .75, grid > .75]
        fractions = [float(np.mean(se[mask] <= .5)) for mask in zones]
        return dict(grid=grid.tolist(), items=items.tolist(), total=total.tolist(), se=se.tolist(),
                    zone_fractions=fractions, adequate=min(fractions) >= .8)


def fit(y, model, nodes=61, regularization=0.):
    x, m = binary(y)
    if model not in ('rasch', '2pl') or not np.isfinite(regularization) or regularization < 0:
        raise ValueError('invalid model or regularization')
    n, s = m.sum(0), x.sum(0)
    if np.any((s == 0) | (s == n)):
        raise ValueError('remove and report extreme and missing items before calibration')
    z, lw = quadrature(nodes)
    initial = np.log((n-s+.5)/(s+.5))
    penalty = np.full(len(n), regularization / 9)
    bounds = [(-6., 6.)] * len(n)
    if model == '2pl':
        initial = np.r_[initial, np.zeros(len(n))]
        penalty = np.r_[penalty, np.full(len(n), regularization)]
        bounds += [(-2., 2.)] * len(n)
    result = minimize(objective, initial, args=(x, m, z, lw, penalty), method='L-BFGS-B',
                      jac=True, bounds=bounds, options={'ftol': 1e-11, 'gtol': 1e-6, 'maxiter': 500})
    b = result.x[:len(n)]
    a = np.exp(result.x[len(n):]) if model == '2pl' else np.ones_like(b)
    boundary = np.any((abs(result.x) >= np.array(bounds)[:, 1]-1e-5).reshape(-1, len(b)), axis=0)
    covariance = observed_covariance(x, m, z, lw, b, a, penalty) if result.success else None
    return Fit(model, b, a, covariance, bool(result.success), int(result.nit), boundary, nodes,
               penalty, str(result.message))
