from concurrent.futures import ProcessPoolExecutor
from functools import partial
from time import perf_counter


def _validate_budget(max_nodes, workers):
    if type(max_nodes) is not int or max_nodes < 0 or type(workers) is not int or workers not in (1, 2):
        raise ValueError('expected a nonnegative node budget and one or two workers')


def run_partitioned(search, *, max_nodes, workers=1):
    _validate_budget(max_nodes, workers)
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


_Frontier = list[tuple[tuple, tuple | None]]


def _walk(length, candidates, preference, branch, budget, stack: _Frontier):
    started = perf_counter()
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
        # A static partition commits its own copy of the root, including its node cost.
        if nodes != 1 or branch != 1:
            stack.append((prefix, choices[1:]))
        if nodes != 1 or branch != 2:
            stack.append((prefix + choices[:1], None))
    status = 'feasible' if witness is not None else ('max_nodes' if stack else 'infeasible')
    return dict(branch=branch, budget=budget, nodes=nodes, status=status,
                witness=witness, seconds=perf_counter()-started), stack


def _search(length, candidates, preference, branch, budget):
    report, _ = _walk(length, candidates, preference, branch, budget, [((), None)])
    return report


def _search_dynamic(length, candidates, preference, max_nodes):
    started = perf_counter()
    walk = partial(_walk, length, candidates, preference, 0)
    root, stack = walk(min(1, max_nodes), [((), None)])
    reports = [root]
    pending = [stack] if stack else []
    nodes, witness = root['nodes'], root['witness']
    chunk = max(1, max_nodes // 16)
    with ProcessPoolExecutor(max_workers=2) as pool:
        while pending and nodes < max_nodes and witness is None:
            # Keep the preferred DFS path intact and give the oldest deferred sibling to the idle worker.
            if len(pending) == 1 and len(pending[0]) > 1:
                pending.append([pending[0].pop(0)])
            remaining = max_nodes - nodes
            budgets = [min(chunk, (remaining + 1) // 2), min(chunk, remaining // 2)]
            if len(pending) == 1:
                budgets = [min(chunk, remaining)]
            batch = list(pool.map(walk, budgets, pending))
            pending = []
            for report, frontier in batch:
                reports.append(report)
                nodes += report['nodes']
                if witness is None:
                    witness = report['witness']
                if frontier:
                    pending.append(frontier)
    status = 'feasible' if witness is not None else 'max_nodes' if pending else 'infeasible'
    return dict(status=status, witness=witness, nodes=nodes, max_nodes=max_nodes,
                wall_seconds=perf_counter()-started, partitions=reports)


def search_sequence(length, candidates, *, preference=None, max_nodes=50000, workers=1, scheduling='static'):
    if type(length) is not int or length < 1:
        raise ValueError('expected a positive sequence length')
    if scheduling not in ('static', 'dynamic'):
        raise ValueError('expected static or dynamic scheduling')
    if scheduling == 'dynamic' and workers == 2:
        _validate_budget(max_nodes, workers)
        report = _search_dynamic(length, candidates, preference, max_nodes)
    else:
        report = run_partitioned(partial(_search, length, candidates, preference),
                                 max_nodes=max_nodes, workers=workers)
    return dict(report, scheduling=scheduling, workers=workers)


def optimize_sequence(length, candidates, *, cost, preference=None, continuation_preference=None, max_nodes=50000):
    if type(length) is not int or length < 1:
        raise ValueError('expected a positive sequence length')
    _validate_budget(max_nodes, 1)
    started = perf_counter()
    stack: _Frontier = [((), None)]
    improvements: list[dict] = []
    nodes = solutions = 0
    while stack and nodes < max_nodes:
        if solutions:
            stack.append(stack.pop(0))
        order = continuation_preference if solutions and continuation_preference is not None else preference
        report, stack = _walk(length, candidates, order, 0, max_nodes-nodes, stack)
        nodes += report['nodes']
        witness = report['witness']
        if witness is None:
            break
        solutions += 1
        value = cost(tuple(witness))
        if not improvements or value < improvements[-1]['cost']:
            improvements.append(dict(node=nodes, witness=witness, cost=value))
    return dict(status='feasible' if solutions else 'max_nodes' if stack else 'infeasible',
                stop='max_nodes' if stack else 'exhausted', nodes=nodes, max_nodes=max_nodes,
                solutions=solutions, improvements=improvements, wall_seconds=perf_counter()-started,
                first=improvements[0] if solutions else None, best=improvements[-1] if solutions else None)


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
