from itertools import permutations
from time import perf_counter


def optimize_rhythm(lengths, repetitions, *, max_duration=11, max_distance=8,
                    max_nodes=None, timeout_ms=None):
    lengths, repetitions = tuple(lengths), tuple(repetitions)
    if not lengths or len(lengths) != len(repetitions):
        raise ValueError('provide a pattern length and repetition count for each voice')
    if any(type(n) is not int or n <= 0 for n in (*lengths, *repetitions, max_duration)):
        raise ValueError('pattern lengths, repetition counts and maximum duration must be positive integers')
    if type(max_distance) is not int or max_distance < 0:
        raise ValueError('invalid end time tolerance')
    if any(n is not None and (type(n) is not int or n <= 0) for n in (max_nodes, timeout_ms)):
        raise ValueError('budgets must be positive integers')

    started = perf_counter()
    deadline = started + timeout_ms / 1000 if timeout_ms else None
    count = len(lengths)
    order = sorted(range(count), key=lambda i: lengths[i])
    lower_bound = count - 1
    patterns = [None] * count
    nodes = 0
    improvements = []
    stop = None

    def search(depth, earliest, latest, occupied, cost):
        nonlocal nodes, stop
        i = order[depth]
        for pattern in permutations(range(max_duration, 0, -1), lengths[i]):
            if max_nodes is not None and nodes >= max_nodes:
                stop = 'max_nodes'
                return
            if deadline is not None and perf_counter() >= deadline:
                stop = 'timeout'
                return
            nodes += 1
            end = sum(pattern) * repetitions[i]
            low, high = (min(earliest, end), max(latest, end)) if depth else (end, end)
            if high - low > max_distance:
                continue
            mask = time = 0
            for _ in range(repetitions[i]):
                for duration in pattern:
                    mask |= 1 << time
                    time += duration
            new_cost = cost + (occupied & mask).bit_count()
            remaining = count - depth - 1
            # Every unassigned voice shares the first onset with the partial score.
            if improvements and new_cost + remaining >= improvements[-1]['cost']:
                continue
            patterns[i] = pattern
            if remaining:
                search(depth + 1, low, high, occupied | mask, new_cost)
            else:
                elapsed = perf_counter() - started
                improvements.append(dict(cost=new_cost, seconds=elapsed, nodes=nodes,
                                         voices=[list(p) * n for p, n in zip(patterns, repetitions)]))
                if new_cost == lower_bound:
                    stop = 'lower_bound'
            if stop:
                return

    if max(lengths) <= max_duration:
        search(0, 0, 0, 0, 0)
    return dict(nodes=nodes, seconds=perf_counter()-started, stop=stop or 'exhausted',
                complete=stop in (None, 'lower_bound'), lower_bound=lower_bound,
                improvements=improvements)
