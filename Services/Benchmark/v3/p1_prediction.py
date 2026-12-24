import numpy as np
from scipy.special import expit

from .irt import empirical, fit
from .statistics import prediction


def _validate(y, families, sources, forms, heldout, draws, seed):
    if (not isinstance(y, np.ndarray) or np.ma.isMaskedArray(y) or y.ndim != 2 or not min(y.shape)
            or y.dtype.kind not in 'buif' or not np.all((y == 0) | (y == 1))):
        raise ValueError('expected a complete binary response matrix')
    for labels in (families, sources, forms, heldout):
        if not isinstance(labels, (list, tuple)) or any(
                not isinstance(s, str) or not s or s != s.strip() for s in labels):
            raise ValueError('expected nonempty string labels')
    if y.shape != (len(families), len(sources)) or len(forms) != len(sources):
        raise ValueError('response and label dimensions differ')
    if ('all' in families or not heldout or len(heldout) != len(set(heldout))
            or not set(heldout) < set(families)):
        raise ValueError('expected distinct held-out families and a separate calibration group')
    if set(forms) != {'reference', 'target'}:
        raise ValueError('expected both reference and target forms')
    if len(set(zip(sources, forms))) != len(set(sources)):
        raise ValueError('a source occurs in both forms')
    if type(draws) is not int or draws < 2 or type(seed) is not int or seed < 0:
        raise ValueError('expected at least two draws and a nonnegative integer seed')


def _screen(calibration, sources, forms):
    items = empirical(calibration)
    counts = {'reference': {}, 'target': {}, 'all': {}}
    for item, source, form in zip(items, sources, forms, strict=True):
        reason = {'basic': 'all_correct', 'challenge': 'all_incorrect', 'candidate': None,
                  'review': ('undefined_rest_correlation' if item['rest_correlation'] is None
                             else 'nonpositive_rest_correlation')}[item['category']]
        item.update(source=source, form=form, rate=item['correct'] / item['n'], exclusion_reason=reason)
        if reason:
            for group in (form, 'all'):
                counts[group][reason] = counts[group].get(reason, 0) + 1
    return items, counts


def _predict(calibration, reference, target, model):
    est = fit(calibration, model)
    reference_only = np.full((len(reference), len(target)), np.nan)
    reference_only[:, ~target] = reference
    theta, sd, se = est.ability(reference_only)
    prob = expit((theta[:, None] - est.b[target]) * est.a[target])
    if not np.isfinite(prob).all():
        raise ValueError(f'{model} cannot predict the complete held-out target matrix')
    diagnostics = dict(converged=est.converged, iterations=est.iterations, message=est.message,
                       boundary=est.boundary.tolist(), covariance_available=est.covariance is not None,
                       information=est.information(),
                       stable=bool(est.converged and est.covariance is not None and not est.boundary.any()),
                       a=est.a.tolist(), b=est.b.tolist(), theta=theta.tolist(), posterior_sd=sd.tolist(),
                       se=[float(v) if np.isfinite(v) else None for v in se], probabilities=prob.tolist())
    return diagnostics, prob


def _evaluate(actual, baseline, rasch, two_pl, families, sources, draws, seed):
    def compare(prob, base):
        return prediction(actual, prob, base, families, sources, draws, seed)

    first = compare(rasch, baseline)
    second = compare(two_pl, baseline)
    return {'baseline': first['baseline'], 'rasch': first['irt'], '2pl': second['irt'],
            'delta': {'rasch': first['delta'], '2pl': second['delta'],
                      '2pl_vs_rasch': compare(two_pl, rasch)['delta']}}


def run(y, families, sources, forms, heldout, draws, seed):
    _validate(y, families, sources, forms, heldout, draws, seed)
    families = np.asarray(families, dtype=object)
    validation = np.isin(families, np.asarray(heldout, dtype=object))
    training = np.flatnonzero(~validation)
    held = np.flatnonzero(validation)
    calibration = y[training].astype(float)
    items, counts = _screen(calibration, sources, forms)
    keep = np.array([item['exclusion_reason'] is None for item in items])
    indices = np.flatnonzero(keep)
    target = np.asarray(forms)[keep] == 'target'
    ref_ids, target_ids = indices[~target], indices[target]
    result = dict(status='historical_exploratory', historical_only=True, formal=False, draws=draws, seed=seed,
                  calibration_rows=training.tolist(), heldout_rows=held.tolist(),
                  heldout_families=families[held].tolist(), items=items, calibrated_items=indices.tolist(),
                  reference_items=ref_ids.tolist(), target_items=target_ids.tolist(),
                  exclusion_counts=counts, fits={}, overall=None, by_family={})
    if not len(ref_ids) or not len(target_ids):
        result.update(status='insufficient', reason='no_candidate_reference_or_target')
        return result

    calibration = calibration[:, keep]
    reference = y[np.ix_(held, ref_ids)]
    rates = calibration[:, target].mean(axis=0)
    result['baseline_rates'] = rates.tolist()
    probabilities = {}
    for model in ('rasch', '2pl'):
        result['fits'][model], probabilities[model] = _predict(calibration, reference, target, model)

    actual = y[np.ix_(held, target_ids)].astype(float)
    baseline = np.broadcast_to(rates, actual.shape)
    labels = families[held]
    groups = np.asarray(sources, dtype=object)[target_ids]

    def evaluate(rows):
        return _evaluate(actual[rows], baseline[rows], probabilities['rasch'][rows],
                         probabilities['2pl'][rows], labels[rows], groups, draws, seed)

    result['overall'] = evaluate(slice(None))
    result['by_family'] = {name: evaluate(labels == name) for name in sorted(heldout)}
    return result
