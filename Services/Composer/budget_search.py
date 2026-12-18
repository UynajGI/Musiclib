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
    stack: list[tuple[tuple, tuple | None]] = [((), None)]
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


def _search_frontier(length, candidates, preference, initial, budget):
    stack = [(initial, None)]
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
        if choices:
            stack.append((prefix, choices[1:]))
            stack.append((prefix + choices[:1], None))
    return dict(nodes=nodes, witness=witness, frontier=stack)


def _search_dynamic(length, candidates, preference, max_nodes, workers):
    started = perf_counter()
    if max_nodes == 0:
        return dict(status='max_nodes', witness=None, nodes=0, max_nodes=0,
                    wall_seconds=perf_counter()-started, partitions=[])
    root_choices = tuple(candidates(()))
    if preference is not None:
        root_choices = tuple(sorted(root_choices, key=lambda x: preference((), x), reverse=True))
    pending = [(choice,) for choice in reversed(root_choices)]
    available = max_nodes - 1
    nodes = 1
    partitions = []
    chunk = max(1, max_nodes // (workers * 8))
    witness = [root_choices[0]] if length == 1 and root_choices else None
    with ProcessPoolExecutor(max_workers=workers) as pool:
        while pending and available and witness is None:
            batch = []
            while pending and available and len(batch) < workers:
                budget = min(chunk, available)
                prefix = pending.pop()
                available -= budget
                future = pool.submit(_search_frontier, length, candidates, preference, prefix, budget)
                batch.append((dict(prefix=list(prefix), budget=budget), future))
            for task, future in batch:
                result = future.result()
                used = result['nodes']
                nodes += used
                partitions.append(dict(prefix=task['prefix'], budget=task['budget'], nodes=used,
                                       status='feasible' if result['witness'] is not None else
                                       'max_nodes' if result['frontier'] else 'infeasible',
                                       witness=result['witness']))
                available += task['budget'] - used
                if result['witness'] is not None and witness is None:
                    witness = result['witness']
                if witness is None:
                    pending.extend(prefix for prefix, _ in result['frontier'])
    status = 'feasible' if witness is not None else 'max_nodes' if pending else 'infeasible'
    return dict(status=status, witness=witness, nodes=nodes, max_nodes=max_nodes,
                wall_seconds=perf_counter()-started, partitions=partitions)


def search_sequence(length, candidates, *, preference=None, max_nodes=50000, workers=1, scheduling='static'):
    if type(length) is not int or length < 1:
        raise ValueError('expected a positive sequence length')
    if scheduling not in ('static', 'dynamic'):
        raise ValueError('expected static or dynamic scheduling')
    if scheduling == 'dynamic':
        if type(max_nodes) is not int or max_nodes < 0 or type(workers) is not int or workers not in (1, 2):
            raise ValueError('expected a nonnegative node budget and one or two workers')
        report = _search_dynamic(length, candidates, preference, max_nodes, workers)
    else:
        report = run_partitioned(partial(_search, length, candidates, preference),
                                 max_nodes=max_nodes, workers=workers)
    return dict(report, scheduling=scheduling, workers=workers)


def _row_choices(size, prefix):
    if not prefix:
        return (0,)
    remaining = set(range(1, size)).difference(prefix)
    intervals = set(range(1, size)).difference((b-a) % size for a, b in zip(prefix, prefix[1:]))
    terminal = size // 2
    if len(remaining) == 1:
        return (terminal,) if (terminal-prefix[-1]) % size in intervals else ()
    starts = remaining - {terminal}
    ends = sum(1 << x for x in remaining)
    cyclic = ends | (ends << size)
    unused = sum(1 << d for d in intervals)
    # Every future departure and every unused interval must occur in some remaining edge.
    covered = 0
    for x in starts | {prefix[-1]}:
        outgoing = (cyclic >> x) & unused
        if not outgoing:
            return ()
        covered |= outgoing
    if covered != unused:
        return ()
    return [x for x in sorted(starts) if (x-prefix[-1]) % size in intervals]


def interval_series(size, *, max_nodes=50000, workers=1, scheduling='static'):
    if type(size) is not int or size < 2 or size % 2:
        raise ValueError('expected an even pitch-class count')
    return search_sequence(size, partial(_row_choices, size), max_nodes=max_nodes,
                           workers=workers, scheduling=scheduling)
