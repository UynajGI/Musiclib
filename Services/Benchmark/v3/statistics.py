from itertools import combinations

import numpy as np
from scipy.optimize import minimize
from scipy.special import expit
from scipy.stats import norm


def interval(draws):
    values = np.asarray(draws, float)
    valid = values[np.isfinite(values)]
    if len(valid) < max(2, .95*len(values)):
        return None
    return np.quantile(valid, [.025, .975]).tolist()


def crossed(values, families, sources, runs, seed, strata=None):
    values = np.asarray(values, float)
    if not (len(values) == len(families) == len(sources)) or not len(values):
        raise ValueError('unmatched bootstrap observations')
    _, f = np.unique(families, return_inverse=True)
    labels, s = np.unique(sources, return_inverse=True)
    groups = dict(zip(sources, strata if strata is not None else ['all']*len(sources)))
    if strata is not None and any(groups[k] != v for k, v in zip(sources, strata)):
        raise ValueError('a source belongs to multiple strata')
    rng = np.random.default_rng(seed)
    nf, ns = int(f.max()+1), len(labels)
    totals = np.zeros((nf, ns))
    counts = np.zeros_like(totals)
    np.add.at(totals, (f, s), values)
    np.add.at(counts, (f, s), 1.)
    strata_indices = [[i for i, key in enumerate(labels) if groups[key] == g] for g in sorted(set(groups.values()))]
    draws = []
    for offset in range(0, runs, 128):
        batch = min(128, runs-offset)
        fw = rng.multinomial(nf, np.ones(nf)/nf, batch)
        sw = np.zeros((batch, ns))
        for indices in strata_indices:
            size = len(indices)
            sw[:, indices] = rng.multinomial(size, np.ones(size)/size, batch)
        d = ((fw @ counts)*sw).sum(1)
        draws.extend(np.divide(((fw @ totals)*sw).sum(1), d, out=np.full(batch, np.nan), where=d > 0))
    ci = interval(draws) if ns > len(strata_indices) else None
    return dict(mean=float(values.mean()), n=len(values), families=nf, sources=ns, ci=ci, runs=runs,
                half_width=(ci[1]-ci[0])/2 if ci else None)


def icc(forms):
    y = np.asarray(forms, float)
    n, k = y.shape
    if n < 2 or k < 2:
        return None
    rows, cols = y.mean(1), y.mean(0)
    msr = k*rows.var(ddof=1)
    msc = n*cols.var(ddof=1)
    mse = np.sum((y-rows[:, None]-cols+y.mean())**2)/((n-1)*(k-1))
    d = msr+(k-1)*mse+k*(msc-mse)/n
    return float((msr-mse)/d) if d > 0 else None


def adjust(pvalues, method):
    values = np.asarray(pvalues, float)
    order = np.argsort(values)
    m = len(order)
    if method == 'holm':
        sorted_q = np.maximum.accumulate(values[order] * np.arange(m, 0, -1))
    elif method == 'bh':
        sorted_q = np.minimum.accumulate((values[order] * m / np.arange(1, m+1))[::-1])[::-1]
    else:
        raise ValueError(method)
    return np.clip(sorted_q[np.argsort(order)], 0., 1.)


def dif_bh(pvalues):
    if any(p is not None and (type(p) not in (float, int) or not 0 <= p <= 1) for p in pvalues):
        raise ValueError('invalid DIF p-value')
    adjusted = adjust([1. if p is None else p for p in pvalues], 'bh')
    return [None if p is None else float(q) for p, q in zip(pvalues, adjusted, strict=True)]


def dif(y, theta, groups, ids):
    if y.ndim != 2 or theta.shape != y.shape or y.shape[1] != len(ids):
        raise ValueError("DIF requires one matching ability column per tested item")
    rows = []
    for dimension, labels in groups.items():
        labels = np.asarray(labels)
        for left, right in combinations(sorted(set(labels)), 2):
            for j, item in enumerate(ids):
                matching = theta[:, j]
                mask = np.isin(labels, [left, right]) & np.isfinite(y[:, j]) & np.isfinite(matching)
                group = (labels[mask] == right).astype(float)
                ability = matching[mask]
                x = np.column_stack((np.ones(len(group)), ability, group, group*ability))
                response = y[mask, j]
                row = dict(dimension=dimension, comparison=[str(left), str(right)], item=item,
                           n=len(group), minimum_group=int(min(group.sum(), len(group)-group.sum())),
                           matched_difference=None, p=None, q=None, material=None, ability_gap=None)
                if row['minimum_group']:
                    row['ability_gap'] = float(abs(ability[group==1].mean() - ability[group==0].mean()))
                rows.append(row)
                if any((group == v).sum() < 5 or np.ptp(response[group == v]) == 0 for v in (0, 1)):
                    continue
                def objective(beta):
                    eta = x @ beta
                    return np.logaddexp(0., eta).sum()-response @ eta, x.T @ (expit(eta)-response)
                lower = max(ability[group==v].min() for v in (0,1))
                upper = min(ability[group==v].max() for v in (0,1))
                grid = np.arange(-2,2.01,.25)
                grid = grid[(grid>=lower) & (grid<=upper)]
                if len(grid) < 2:
                    continue
                fit = minimize(objective, np.zeros(4), jac=True, method='BFGS')
                prob = expit(x @ fit.x)
                info = (x.T*(prob*(1-prob))) @ x
                if not fit.success or np.linalg.cond(info) > 1e7 or max(abs(fit.x)) > 12:
                    continue
                intercept, slope, offset, interaction = fit.x
                eta = intercept+slope*grid
                effects = expit(eta+offset+interaction*grid)-expit(eta)
                covariance = np.linalg.inv(info)[2:,2:]
                statistic = fit.x[2:] @ np.linalg.solve(covariance, fit.x[2:])
                # Joint Wald test, chi-square survival with two degrees of freedom.
                row.update(p=float(np.exp(-statistic/2)), matched_difference=float(effects[np.argmax(abs(effects))]),
                           grid=grid.tolist(), effects=effects.tolist(), offset=float(offset), interaction=float(interaction))
    for row, q in zip(rows, dif_bh([r['p'] for r in rows]), strict=True):
        if q is not None:
            row.update(q=q, material=q <= .05 and abs(row['matched_difference']) >= .1)
    return rows


def link(reference, repeat, ids, model):
    if len(ids) < 3 or len(ids) != len(set(ids)):
        raise ValueError('need three distinct common anchors')
    x, y = np.asarray(reference, float), np.asarray(repeat, float)
    if x.shape != (len(ids),) or x.shape != y.shape or not np.isfinite(x+y).all() or min(x.std(), y.std()) < 1e-6:
        raise ValueError('unidentified link')
    scale = x.std()/y.std() if model == '2pl' else 1.
    shift = x.mean()-scale*y.mean()
    drift = y*scale+shift-x
    return dict(scale=float(scale), shift=float(shift), drift=dict(zip(ids, drift.tolist())),
                stable_fraction=float(np.mean(abs(drift) <= .30)), robust_shift=float(np.median(x-scale*y)))


def prediction(actual, prob, baseline, families, sources, runs, seed):
    use = np.isfinite(actual) & np.isfinite(prob) & np.isfinite(baseline)
    if not use.any():
        return None
    y, p, base = actual[use], prob[use], baseline[use]
    f = np.broadcast_to(np.asarray(families)[:, None], actual.shape)[use]
    s = np.broadcast_to(np.asarray(sources), actual.shape)[use]
    def loss(v):
        v = np.clip(v, 1e-9, 1-1e-9)
        return -y*np.log(v)-(1-y)*np.log1p(-v)
    def metrics(v):
        bins = []
        for k in range(10):
            mask = np.minimum((v*10).astype(int), 9) == k
            if mask.any():
                bins.append(dict(bin=k, n=int(mask.sum()), predicted=float(v[mask].mean()), actual=float(y[mask].mean())))
        return dict(log_loss=float(loss(v).mean()), brier=float(np.mean((v-y)**2)), bins=bins,
                    ece=sum(abs(b['predicted']-b['actual'])*b['n'] for b in bins)/len(v))
    differences = loss(p)-loss(base)
    delta = crossed(differences, f, s, runs, seed)
    ci = delta['ci']
    reasons = []
    if delta['families'] == 1:
        reasons.append('single_family')
    if delta['sources'] == 1:
        reasons.append('single_source')
    elif ci is None:
        reasons.append('insufficient_draws')
    if np.ptp(differences) <= 1e-12:
        reasons.append('constant_difference')
    elif ci and ci[1]-ci[0] <= 1e-12:
        reasons.append('zero_width')
    delta.update(degenerate=bool(reasons), reasons=reasons)
    return dict(irt=metrics(p), baseline=metrics(base), delta=delta)


def power(n_sources, n_per_group, comparisons, runs, seed, discordance):
    if not .05 <= discordance <= 1 or min(n_sources, n_per_group, comparisons, runs) < 1:
        raise ValueError('invalid power design')
    rng = np.random.default_rng(seed)
    pairs = rng.multinomial(n_sources, [(discordance+.05)/2, (discordance-.05)/2, 1-discordance], runs)
    z = abs(pairs[:, 0]-pairs[:, 1])/np.sqrt(np.maximum(1, pairs[:, 0]+pairs[:, 1]))
    p1, p2 = rng.binomial(n_per_group, [[.45], [.55]], (2, runs))/n_per_group
    pooled = (p1+p2)/2
    dif_z = abs(p1-p2)/np.sqrt(np.maximum(1e-12, 2*pooled*(1-pooled)/n_per_group))
    threshold = norm.isf(.025/comparisons)
    return dict(paired=float(np.mean(z >= threshold)), dif=float(np.mean(dif_z >= threshold)),
                runs=runs, comparisons=comparisons, discordance=discordance,
                sources=n_sources, models_per_group=n_per_group, correction='Holm first step')
