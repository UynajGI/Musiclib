from itertools import permutations
from time import perf_counter


def optimize_rhythm(lengths, repetitions, *, max_duration=11, max_distance=8,
                    end_units=None, max_nodes=None, timeout_ms=None):
    lengths, repetitions = tuple(lengths), tuple(repetitions)
    if not lengths or len(lengths) != len(repetitions):
        raise ValueError('provide a pattern length and repetition count for each voice')
    if any(type(n) is not int or n <= 0 for n in (*lengths, *repetitions, max_duration)):
        raise ValueError('pattern lengths, repetition counts and maximum duration must be positive integers')
    if end_units is not None and (type(end_units) is not int or end_units <= 0):
        raise ValueError('expected a positive integer end time')
    if type(max_distance) is not int or max_distance < 0:
        raise ValueError('invalid end time tolerance')
    if any(n is not None and (type(n) is not int or n <= 0) for n in (max_nodes, timeout_ms)):
        raise ValueError('budgets must be positive integers')

    started = perf_counter()
    deadline = started + timeout_ms / 1000 if timeout_ms else None
    count = len(lengths)
    lower_bound = count - 1
    patterns: list[tuple[int, ...]] = [()] * count
    nodes = 0
    improvements = []
    stop = None
    catalogs = {}
    voices = list(zip(lengths, repetitions))

    def visit():
        nonlocal nodes, stop
        if max_nodes is not None and nodes >= max_nodes:
            stop = 'max_nodes'
        elif deadline is not None and perf_counter() >= deadline:
            stop = 'timeout'
        else:
            nodes += 1
        return not stop

    def catalog(n, repeats):
        rows: list[tuple[tuple[int, ...], int, list[int]]] = []
        by_end: dict[int, int] = {}
        by_onset: dict[int, int] = {}
        for pattern in permutations(range(max_duration, 0, -1), n):
            if not visit():
                return
            if end_units is not None and sum(pattern) * repeats != end_units:
                continue
            bit = 1 << len(rows)
            starts = []
            t = 0
            for _ in range(repeats):
                for duration in pattern:
                    if t:
                        starts.append(t)
                        by_onset[t] = by_onset.get(t, 0) | bit
                    t += duration
            by_end[t] = by_end.get(t, 0) | bit
            rows.append((pattern, t, starts))
        catalogs[n, repeats] = rows, by_end, by_onset

    def search(domains, occupied, cost, target):
        nonlocal stop
        i = min(domains, key=lambda j: domains[j].bit_count())
        choices = domains[i]
        rows = catalogs[voices[i]][0]
        while choices:
            if not visit():
                return
            bit = choices & -choices
            choices ^= bit
            pattern, end, starts = rows[bit.bit_length()-1]
            new_cost = cost + sum(t in occupied for t in starts)
            if new_cost > target:
                continue
            patterns[i] = pattern
            if len(domains) == 1:
                found = perf_counter()
                if deadline is not None and found > deadline:
                    stop = 'timeout'
                    return
                improvements.append(dict(cost=new_cost, seconds=found-started, nodes=nodes,
                                         voices=[list(p)*n for p, n in zip(patterns, repetitions)]))
                if new_cost == lower_bound:
                    stop = 'lower_bound'
                return
            next_domains = {}
            for j, domain in domains.items():
                if i == j:
                    continue
                _, by_end, by_onset = catalogs[voices[j]]
                compatible = 0
                for finish, mask in by_end.items():
                    if abs(finish-end) <= max_distance:
                        compatible |= mask
                domain &= compatible
                if target == lower_bound:
                    for t in starts:
                        domain &= ~by_onset.get(t, 0)
                if not domain:
                    break
                next_domains[j] = domain
            else:
                before = len(improvements)
                search(next_domains, occupied.union(starts), new_cost, target)
                if stop or len(improvements) > before:
                    return

    def solve():
        if max(lengths) > max_duration:
            return
        for n, r in dict.fromkeys(voices):
            catalog(n, r)
            if stop:
                return
        domains = {i: (1 << len(catalogs[v][0])) - 1 for i, v in enumerate(voices)}
        # Establish feasibility first, then prove the smallest attainable collision count.
        search(domains, set(), lower_bound, sum(n*r for n, r in voices))
        if stop or not improvements:
            return
        for target in range(lower_bound, improvements[0]['cost']):
            search(domains, set(), lower_bound, target)
            if stop or len(improvements) > 1:
                return

    solve()
    return dict(nodes=nodes, seconds=perf_counter()-started, stop=stop or 'exhausted',
                complete=stop in (None, 'lower_bound'), lower_bound=lower_bound,
                improvements=improvements)
