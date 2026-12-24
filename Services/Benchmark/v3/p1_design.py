from itertools import product

import numpy as np

from .registry import REGISTRY
from .statistics import interval


def _lineages(rng, groups, families, per_family, batch):
    sizes = np.array([len(g) for g in groups])
    offsets = sizes.cumsum() - sizes
    selected = rng.integers(len(groups), size=(batch, families, 1))
    indices = offsets[selected] + rng.integers(sizes[selected], size=(batch, families, per_family))
    order = np.concatenate(groups)
    flat = order[indices] + len(order)*np.arange(batch)[:, None, None]
    return np.bincount(flat.ravel(), minlength=batch*len(order)).reshape(batch, -1)


def _icc(counts, reference, target):
    n = counts.sum(axis=1)
    mean = (reference+target)/2
    delta = target-reference
    row = (counts*mean).sum(1)/n
    change = (counts*delta).sum(1)/n
    msr = 2*(counts*(mean-row[:, None])**2).sum(1)/(n-1)
    mse = (counts*(delta-change[:, None])**2).sum(1)/(2*(n-1))
    msc = n*change**2/2
    d = msr+mse+2*(msc-mse)/n
    return np.divide(msr-mse, d, out=np.full_like(d, np.nan), where=d > 0)


def _stratified_scores(rng, matrix, columns, size, batch):
    scores = []
    quota, extra = divmod(size, len(columns))
    for i, idx in enumerate(columns):
        count = quota + int(i < extra)
        weights = rng.multinomial(count, np.full(len(idx), 1/len(idx)), size=batch)
        scores.append((weights @ matrix[:, idx].T)/count)
    return np.stack(scores)


def simulate(y, families, sources, forms, strata, *, n_sources, n_families, per_family, draws, seed):
    matrix = np.asarray(y, float)
    if matrix.shape != (len(families), len(sources)) or not np.isin(matrix, [0, 1]).all():
        raise ValueError('expected complete binary lineage by source matrix')
    if len(sources) != len(set(sources)) or not len(sources) == len(forms) == len(strata):
        raise ValueError('one distinct source per column required')
    if set(forms) != {'reference', 'target'} or len(set(families)) < 2:
        raise ValueError('two forms and multiple families required')
    if any(type(n) is not int or n < 1 for n in (n_sources, n_families, per_family, draws)):
        raise ValueError('positive integer design sizes required')
    labels = sorted(set(strata))
    if n_sources < len(labels) or draws < 2 or n_families < 2:
        raise ValueError('insufficient design size')
    groups = [np.flatnonzero(np.asarray(families) == name) for name in sorted(set(families))]
    columns = [[np.flatnonzero((np.asarray(forms) == form) & (np.asarray(strata) == label))
                for label in labels] for form in ('reference', 'target')]
    if any(len(idx) < 2 for pair in columns for idx in pair):
        raise ValueError('need replicated sources in each form and stratum')
    streams = np.random.SeedSequence(seed).spawn(3)
    models, ref, tgt = map(np.random.default_rng, streams)
    size = n_families*per_family
    results = []
    for start in range(0, draws, 128):
        batch = min(128, draws-start)
        counts = _lineages(models, groups, n_families, per_family, batch)
        a = _stratified_scores(ref, matrix, columns[0], n_sources, batch)
        b = _stratified_scores(tgt, matrix, columns[1], n_sources, batch)
        # 每次抽取的谱系在两卷与各层共用；来源在卷内按层独立抽取。
        x, z = a.mean(0), b.mean(0)
        left, right = (counts*x).sum(1)/size, (counts*z).sum(1)/size
        cells = ((a+b)*counts).sum(2)/(2*size)
        results.append(np.vstack(((left+right)/2, left, right, cells, right-left, _icc(counts, x, z))))
    stats = np.concatenate(results, axis=1)
    widths = {}
    for key, values in zip(['all', 'reference', 'target', *('stratum:'+s for s in labels)], stats[:-2], strict=True):
        lo, hi = interval(values)
        widths[key] = dict(mean=float(values.mean()), ci=[lo, hi], half_width=(hi-lo)/2)
    limits = REGISTRY['thresholds']
    failures = [key for key, row in widths.items() if row['half_width'] > limits[
        'overall_half_width' if key == 'all' else 'subgroup_half_width']]
    valid = stats[-1, np.isfinite(stats[-1])]
    return dict(sources_per_form=n_sources, families=n_families, lineages_per_family=per_family,
                lineages=size, draws=draws, seed=seed, rates=widths, width_excess=failures,
                difference_ci=interval(stats[-2]), raw_icc=dict(valid=len(valid), ci=interval(stats[-1]),
                median=float(np.median(valid)) if len(valid) else None))


def grid(y, families, sources, forms, strata, *, sizes, family_counts, lineage_counts, draws, seed):
    if draws < REGISTRY['resamples']:
        raise ValueError('insufficient planning replications')
    designs = list(product(sizes, family_counts, lineage_counts))
    if not designs or len(set(designs)) != len(designs):
        raise ValueError('empty or repeated designs')
    return [simulate(y, families, sources, forms, strata, n_sources=s, n_families=f, per_family=n,
                     draws=draws, seed=seed+i) for i, (s, f, n) in enumerate(designs)]
