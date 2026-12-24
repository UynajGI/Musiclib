import numpy as np

from .irt import empirical, fit
from .statistics import link


def _refit(y, columns, model):
    matrix = y[:, columns]
    extreme = np.ptp(matrix, axis=0) == 0
    retained = columns[~extreme]
    if len(retained) < 3:
        return None, retained, dict(extreme=columns[extreme].tolist(), reason='too_few_items')
    est = fit(matrix[:, ~extreme], model)
    info = est.information()
    return est, retained, dict(extreme=columns[extreme].tolist(), retained=retained.tolist(),
                               boundary=retained[est.boundary].tolist(), converged=est.converged,
                               covariance=est.covariance is not None, zone_fractions=info['zone_fractions'])


def _stable(est):
    return est is not None and est.converged and est.covariance is not None and not est.boundary.any()


def _anchors(y, repeat, forms, model, count):
    candidates = np.array([i for i, item in enumerate(empirical(y)) if item['category'] == 'candidate'], int)
    first, columns, pilot = _refit(y, candidates, model)
    report = dict(pilot=pilot, requested=count, anchors=[], link=None)
    if first is None or not first.converged:
        return dict(report, reason='initial_fit_unavailable')
    first, columns, report['selection'] = _refit(y, columns[~first.boundary], model)
    if not _stable(first):
        return dict(report, reason='selection_fit_unstable')
    ref = np.flatnonzero(forms[columns] == 'reference')
    if len(ref) < count:
        return dict(report, reason='too_few_reference_candidates')
    order = ref[np.argsort(first.b[ref], kind='stable')]
    positions = order[np.floor((np.arange(count)+.5)*len(ref)/count).astype(int)]
    anchors = columns[positions]
    report['anchors'] = anchors.tolist()
    second, retained, report['repeat'] = _refit(repeat, columns, model)
    lost = sorted(set(report['anchors'])-set(retained.tolist()))
    if lost:
        return dict(report, reason='extreme_repeat_anchor', unavailable=lost)
    if not _stable(second):
        return dict(report, reason='repeat_fit_unstable')
    if not np.array_equal(columns, retained):
        return dict(report, reason='repeat_item_set_changed')
    if min(first.b[positions].std(), second.b[positions].std()) < 1e-6:
        return dict(report, reason='unidentified_link')
    report['link'] = link(first.b[positions], second.b[positions], list(map(str, anchors)), model)
    return report


def split_calibration(y, families, forms, *, count, seed):
    y = np.asarray(y, float)
    families, forms = np.asarray(families), np.asarray(forms)
    if (y.shape != (len(families), len(forms)) or not np.isin(y, [0, 1]).all()
            or set(forms) != {'reference', 'target'} or type(count) is not int or count < 3):
        raise ValueError('invalid calibration design')
    rng = np.random.default_rng(seed)
    groups = [rng.permutation(np.flatnonzero(families == f)) for f in np.unique(families)]
    if len(groups) < 2 or any(len(g) < 2 for g in groups):
        raise ValueError('need multiple lineages in each calibration family')
    a, b = [np.concatenate([g[i::2] for g in groups]) for i in (0, 1)]
    return dict(seed=seed, formal=False, selection_rows=a.tolist(), repeat_rows=b.tolist(),
                models={m: _anchors(y[a], y[b], forms, m, count) for m in ('rasch', '2pl')})
