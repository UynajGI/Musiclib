from .generator_plan import Grammar, Plan, q


def enclose(plan: Plan, part: str, section: str, *, prefix, suffix, durations, direction: int,
            distances=(1, 1), method='phrase') -> Plan:
    if type(direction) is not int or direction not in (-1, 1):
        raise ValueError('expected a signed approach direction')
    if len(distances) != 2 or any(type(n) != int or n not in (1, 2) for n in distances):
        raise ValueError('expected two chromatic or whole-step distances')
    first, second, target = map(q, durations)
    before, after = [tuple((role, q(d)) for role, d in group) for group in (prefix, suffix)]
    if any(role not in ('C', 'X', 'S', 'R') for role, _ in before + after):
        raise ValueError('unsupported surrounding role')
    events = (*before, ('X', first), ('A', second), ('C', target), *after)
    if any(d <= 0 for _, d in events):
        raise ValueError('positive durations required')
    start, end = plan.span(section)
    if sum(d for _, d in events) != end - start:
        raise ValueError('enclosure must fill the section')
    body = ' '.join(f'{role}({d})' for role, d in events)
    grammar = Grammar.bar(end - start, [(1, body)], direction=direction, distance=(distances[1],))
    if method == 'phrase':
        plan = plan.phrase(part, section, grammar)
    elif method == 'propose':
        plan = plan.propose(part, grammar, section=section, hard=True)
    else:
        raise ValueError('expected phrase or propose')
    onset = start + sum(d for _, d in before)
    return plan.develop(part, (onset, onset + first), at=onset + first + second,
                        stretch=target / first, transpose=-direction * distances[0])
