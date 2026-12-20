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


def simulation_mask(paths, n, p):
    from .pilot import read
    from .private import assignments
    sources, roster = map(read, paths)
    items = assignments(sources, roster)
    verified = [m for m in roster if m['role']=='calibration' and m['exposure']=='verified']
    mask = allocation(verified, items)
    if mask.shape != (n, p) or not describe(mask)['balanced']:
        raise ValueError('expected balanced incomplete blocks matching simulation dimensions')
    return mask
