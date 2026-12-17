from concurrent.futures import ProcessPoolExecutor
from functools import partial
from time import perf_counter


def run_partitioned(search, *, max_nodes, workers=1):
    if type(max_nodes) is not int or max_nodes < 0 or type(workers) is not int or workers not in (1, 2):
        raise ValueError('expected a nonnegative node budget and one or two workers')
    started = perf_counter()
    if workers == 1:
        reports = [search(0, max_nodes)]
    else:
        budgets = ((max_nodes+1)//2, max_nodes//2)
        with ProcessPoolExecutor(max_workers=2) as pool:
            reports = list(pool.map(search, (1, 2), budgets))
    elapsed = perf_counter()-started
    nodes = sum(r['nodes'] for r in reports)
    witness = next((r['witness'] for r in reports if r['witness'] is not None), None)
    status = 'feasible' if witness is not None else (
        'max_nodes' if any(r['status'] == 'max_nodes' for r in reports) else 'infeasible')
    return dict(status=status, witness=witness, nodes=nodes, max_nodes=max_nodes,
                wall_seconds=elapsed, partitions=reports)


def _search(length, candidates, preference, branch, budget):
    started = perf_counter()
    stack = [((), None)]
    nodes = 0
    witness = None
    while stack and nodes < budget:
        prefix, choices = stack.pop()
        nodes += 1
        while len(prefix) < length:
            if choices is None:
                choices = tuple(candidates(prefix))
                if preference is not None:
                    choices = tuple(sorted(choices, key=lambda x: preference(prefix, x), reverse=True))
            if len(choices) != 1:
                break
            prefix += choices
            choices = None
        if len(prefix) == length:
            witness = list(prefix)
            break
        if not choices:
            continue
        # A partition commits its own copy of the root, including its node cost.
        if nodes != 1 or branch != 1:
            stack.append((prefix, choices[1:]))
        if nodes != 1 or branch != 2:
            stack.append((prefix + choices[:1], None))
    status = 'feasible' if witness is not None else ('max_nodes' if stack else 'infeasible')
    return dict(branch=branch, budget=budget, nodes=nodes, status=status,
                witness=witness, seconds=perf_counter()-started)


def search_sequence(length, candidates, *, preference=None, max_nodes=50000, workers=1):
    if type(length) is not int or length < 1:
        raise ValueError('expected a positive sequence length')
    return run_partitioned(partial(_search, length, candidates, preference),
                           max_nodes=max_nodes, workers=workers)


def _row_choices(size, prefix):
    if not prefix:
        return (0,)
    taken = {(b-a) % size for a, b in zip(prefix, prefix[1:])}
    domain = (size//2,) if len(prefix) == size-1 else range(1, size)
    return [x for x in domain if x not in prefix and (x == size//2) == (len(prefix) == size-1)
            and (x-prefix[-1]) % size not in taken]


def interval_series(size, *, max_nodes=50000, workers=1):
    if type(size) is not int or size < 2 or size % 2:
        raise ValueError('expected an even pitch-class count')
    return search_sequence(size, partial(_row_choices, size), max_nodes=max_nodes, workers=workers)
