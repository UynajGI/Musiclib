from itertools import combinations

import numpy as np

from ..benchmark import digest


def allocation(roster, items):
    assigned = [set(m['assigned']) for m in roster]
    return np.array([[i['id'] in row for i in items] for row in assigned], dtype=bool)


def describe(mask):
    n, p = mask.shape
    counts = mask.sum(0)
    common = counts == n
    variable = mask[:, ~common].astype(int)
    loads = variable.sum(1)
    cooccurrence = variable.T @ variable
    pairs = cooccurrence[np.triu_indices(variable.shape[1], 1)]
    balanced = bool(pairs.size and common.any() and loads.min() >= 2 and not np.ptp(loads)
                    and not np.ptp(counts[~common]) and pairs.min() > 0 and not np.ptp(pairs))
    return dict(models=n, items=p, assignment_digest=digest(mask.tolist()), common=int(common.sum()),
                counts=counts.tolist(), balanced=balanced, block_size=int(loads.min()) if balanced else None,
                pair_frequency=int(pairs.min()) if balanced else None)


def pair_labels(roster, pair):
    left, right = pair['comparison']
    return np.array([{left:0, right:1}.get(m[pair['dimension']], -1) for m in roster])


def pair_plan(mask, roster):
    result = []
    for dimension in ('family','format','adapter'):
        for names in combinations(sorted({m[dimension] for m in roster}), 2):
            pair = dict(dimension=dimension, comparison=list(names))
            labels = pair_labels(roster, pair)
            counts = [mask[labels==k].sum(0) for k in (0,1)]
            minimum, total = np.minimum(*counts), counts[0]+counts[1]
            j = min(range(mask.shape[1]), key=lambda k:(minimum[k],total[k],k))
            result.append(dict(pair, item_index=j, minimum_group=int(minimum[j]), n=int(total[j]),
                               labels_digest=digest(labels.tolist())))
    return result


def registered_blocks(paths):
    from .pilot import read
    from .private import assignments
    sources, roster = map(read, paths)
    items = assignments(sources, roster)
    verified = [m for m in roster if m['role']=='calibration' and m['exposure']=='verified']
    mask = allocation(verified, items)
    if not verified or not describe(mask)['balanced']:
        raise ValueError('expected balanced incomplete blocks')
    return mask, verified


def simulation_mask(paths, n, p):
    mask, _ = registered_blocks(paths)
    if mask.shape != (n, p):
        raise ValueError('expected balanced incomplete blocks matching simulation dimensions')
    return mask
