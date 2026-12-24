from collections import Counter

import numpy as np
from scipy.special import expit, logsumexp

from .blocks import allocation, describe, joint_design
from .irt import binary, empirical, fit, quadrature
from .simulate import residual_statistics
from .statistics import dif, link, prediction


def leave_one_out(est, y):
    x, m = binary(y)
    z, lw = quadrature(est.nodes)
    logits = (z[:, None]-est.b)*est.a
    softplus = np.logaddexp(0, logits)
    full = x @ logits.T - m @ softplus.T + lw
    result = np.empty_like(x)
    for j in range(x.shape[1]):
        rest = full - x[:, j:j+1]*logits[:, j] + m[:, j:j+1]*softplus[:, j]
        posterior_mass = np.exp(rest-logsumexp(rest, axis=1, keepdims=True))
        result[:, j] = posterior_mass @ z
    result[m.sum(1)[:, None] == m] = np.nan
    return result


def connected(y):
    m = np.isfinite(y)
    if not m.any(0).all() or not m.any(1).all():
        return False
    visited = {0}
    while True:
        linked = set(np.flatnonzero(m[:, m[list(visited)].any(0)].any(1)))
        if linked == visited:
            return len(linked) == len(y)
        visited = linked


def matrix(models, items, outcomes):
    lineages = [m['lineage'] for m in models]
    families = {m['family'] for m in models if m['role'] == 'calibration'}
    held = {m['family'] for m in models if m['role'] == 'validation'}
    if "all" in families | held or families & held or len(set(lineages)) != len(lineages) or any(
            m['role'] not in ('calibration', 'validation') or m['kind'] != 'learned' for m in models):
        raise ValueError('invalid independent model roster')
    if len(set(i['parent'] for i in items)) != len(items) or len({i['scale'] for i in items}) != 1:
        raise ValueError('expected one primary item per parent in one subscale')
    forms = {form: {i['source'] for i in items if i['form'] == form} for form in ('reference', 'target')}
    if forms['reference'] & forms['target'] or any(i['form'] not in forms for i in items):
        raise ValueError('overlap or invalid form')
    keys = {(m['lineage'], i['id']) for m in models for i in items}
    if len(keys) != len(models)*len(items) or outcomes.keys() != keys:
        raise ValueError('incomplete or duplicate response roster')
    y = np.full((len(models), len(items)), np.nan)
    missing = []
    for j, item in enumerate(items):
        reasons = Counter()
        for k, model in enumerate(models):
            value = outcomes[model['lineage'], item['id']]
            if value in ('planned', 'infrastructure'):
                reasons[value] += 1
            elif type(value) is int and value in (0, 1):
                y[k, j] = value
            else:
                raise ValueError('unknown first response')
        missing.append(dict(reasons))
    return y, missing


def abilities(est, y, models):
    theta, fixed, total = est.ability(y)
    rows = []
    for m, t, f, se in zip(models, theta, fixed, total, strict=True):
        rows.append(dict(lineage=m['lineage'], theta=float(t) if np.isfinite(t) else None,
                         posterior_sd=float(f) if np.isfinite(f) else None,
                         se=float(se) if np.isfinite(se) else None,
                         ci=[float(t-1.96*se), float(t+1.96*se)] if np.isfinite(se) else None))
    return rows


def prediction_coverage(families, reference_n, target_n, eligible):
    coverage = {}
    for name in sorted(set(families)):
        registered = families == name
        use = registered & eligible
        nr = int(reference_n[registered].sum())
        nt = int(target_n[registered].sum())
        reasons = []
        if not nr:
            reasons.append('no_reference')
        if not nt:
            reasons.append('no_target')
        if not reasons and not use.any():
            paired = registered & (reference_n > 0) & (target_n > 0)
            reasons.append('nonfinite_ability' if paired.any() else 'no_paired_lineage')
        coverage[str(name)] = dict(registered=int(registered.sum()), eligible=int(use.sum()),
                                   reference_n=nr, target_n=nt, predicted_n=int(target_n[use].sum()), reasons=reasons)
    return coverage


def analyze(models, items, outcomes, runs, seed, thresholds=None):
    y, missing = matrix(models, items, outcomes)
    training = np.array([m['role'] == 'calibration' for m in models])
    roster = [m for m in models if m['role'] == 'calibration']
    held = [m for m in models if m['role'] == 'validation']
    if not roster:
        raise ValueError('no calibration group')
    planned = np.array([[outcomes[m['lineage'], i['id']] != 'planned' for i in items] for m in models])
    if any('assigned' in m for m in models) and not np.array_equal(allocation(models, items), planned):
        raise ValueError('responses differ from frozen assignments')
    stats = empirical(y[training])
    for j, (row, item) in enumerate(zip(stats, items)):
        expected = int(planned[training, j].sum())
        expected_held = int(planned[~training, j].sum())
        observed_held = int(np.isfinite(y[~training, j]).sum())
        row.update(item=item['id'], source=item['source'], parent=item['parent'], reasons=missing[j],
                   assigned=expected, planned_missing=len(roster)-expected, infrastructure=expected-row['n'],
                   validation=dict(assigned=expected_held, n=observed_held, planned_missing=len(held)-expected_held,
                                   infrastructure=expected_held-observed_held),
                   families=len({m['family'] for k, m in enumerate(roster) if np.isfinite(y[training, j][k])}))
    keep = np.array([r['category'] == 'candidate' for r in stats])
    ids = [i['id'] for i, k in zip(items, keep) if k]
    forms = np.array([i['form'] for i, k in zip(items, keep) if k])
    target = forms == 'target'
    calibration = y[training][:, keep]
    validation = y[~training][:, keep]
    result = dict(items=stats, calibrated_items=ids, lineages=len(roster), held=len(held),
                  allocation=describe(planned[training][:, keep]), connected=bool(ids) and connected(calibration),
                  families=len(set(m['family'] for m in roster)), sources=len({i['source'] for i in items}),
                  complete=not any('infrastructure' in r for r in missing), fits={}, status='insufficient')
    if len(roster) < 5 or len(ids) < 3 or not result['connected']:
        result['reason'] = 'too_few_lineages_or_items_or_disconnected'
        return result
    result['status'] = 'exploratory'
    if result['allocation']['balanced'] or planned[training][:, keep].all():
        result['dif_design'] = joint_design(planned[training][:, keep], roster, ids)
        result['dif_pairs'] = result['dif_design']['pairs']
    groups = {key: [m[key] for m in roster] for key in ('family', 'format', 'adapter')}
    for model in ('rasch', '2pl'):
        est = fit(calibration, model)
        alt = fit(calibration, model, regularization=1.)
        stable = est.converged and est.covariance is not None and not est.boundary.any()
        info = est.information()
        theta, _, _ = est.ability(calibration)
        q3, infit, diag = residual_statistics(calibration, theta, est.b, est.a)
        limit = thresholds.get(model) if thresholds else None
        pairs, warnings = [], []
        if limit:
            pairs = [[ids[i], ids[j]] for i, j in zip(*np.where(np.triu(q3, 1) > limit['max_q3']))]
            warnings = [k for k, v in diag.items() if v > limit[k]]
        se = np.sqrt(est.covariance.diagonal()).tolist() if est.covariance is not None else None
        matching = leave_one_out(est, calibration)
        observed = np.isfinite(calibration)
        zones = [(observed & test).sum(0) for test in (matching < -.75, abs(matching) <= .75, matching > .75)]
        data = dict(converged=est.converged, message=est.message, stable=bool(stable), iterations=est.iterations,
                    boundary=est.boundary.tolist(), b=est.b.tolist(), a=est.a.tolist(), parameter_se=se,
                    regularized_delta_b=(alt.b-est.b).tolist(), regularized_delta_loga=np.log(alt.a/est.a).tolist(),
                    fit=diag, residual_limits=limit, residual_alerts=warnings, dependent_pairs=pairs,
                    infit=infit.tolist(), residual_q3=q3.tolist(), information=info,
                    calibration_zones=dict(zip(ids, np.array(zones).T.tolist(), strict=True)),
                    calibration=abilities(est, calibration, roster), dif=dif(calibration, matching, groups, ids))
        result['fits'][model] = data
        if not held:
            continue
        reference_only = validation.copy()
        reference_only[:, target] = np.nan
        data['validation'] = abilities(est, reference_only, held)
        t = np.asarray([row['theta'] for row in data['validation']], float)
        prob = expit((t[:, None]-est.b[target])*est.a[target])
        base = np.broadcast_to(np.nanmean(calibration[:, target], axis=0), prob.shape)
        families = np.array([m['family'] for m in held])
        sources = [i['source'] for i, k in zip(items, keep) if k and i['form'] == 'target']
        reference_n = np.isfinite(reference_only).sum(1)
        target_n = np.isfinite(validation[:, target]).sum(1)
        eligible = np.isfinite(t) & (reference_n > 0) & (target_n > 0)
        for row, m, nr, nt in zip(data['validation'], held, reference_n, target_n, strict=True):
            row.update(family=m['family'], reference_n=int(nr), target_n=int(nt))
        data['prediction_coverage'] = prediction_coverage(families, reference_n, target_n, eligible)
        joint = len(set(families[eligible])) > 2
        data['prediction_scope'] = 'joint_exploratory' if joint else 'family_only'
        masks = {str(name): eligible & (families == name) for name in sorted(set(families))}
        if joint:
            masks['all'] = eligible
        data['prediction'] = {name: prediction(validation[rows][:, target], prob[rows], base[rows],
                                               families[rows], sources, runs, seed) for name, rows in masks.items()}
    return result


def anchor_drift(first, repeat, anchors, model):
    if not all(x['fits'][model]['stable'] for x in (first, repeat)):
        raise ValueError('unstable scale')
    def values(report):
        params = dict(zip(report['calibrated_items'], report['fits'][model]['b'], strict=True))
        return [params[key] for key in anchors]
    return link(values(first), values(repeat), anchors, model)
