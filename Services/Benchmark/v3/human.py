from collections import Counter, defaultdict
from unicodedata import normalize

import numpy as np
from scipy.stats import binomtest

from ..benchmark import digest
from .statistics import crossed, interval


def proportion(successes, n):
    if n == 0:
        return dict(n=0, estimate=None, ci=None)
    ci = binomtest(successes, n).proportion_ci()
    return dict(n=n, estimate=successes/n, ci=[float(ci.low), float(ci.high)])


def alpha(ratings):
    matched = [v for v in ratings if len(v) >= 2]
    n = sum(map(len, matched))
    s = sum(map(sum, matched))
    if s in (0, n):
        return None
    observed = sum(2*sum(v)*(len(v)-sum(v))/(len(v)-1) for v in matched)
    return 1-observed/(2*s*(n-s)/(n-1))


def identity_key(name):
    if not isinstance(name, str) or not name or name.strip() != name or not name.isprintable():
        return None
    return normalize('NFKC', name).casefold()


def panel(rows, role):
    ids = {}
    for person in rows:
        name = person.get('id')
        normalized = identity_key(name)
        if normalized is None:
            raise ValueError('invalid participant ID')
        if not all(person[k] for k in ('consent', 'retention', 'compensation', 'anonymization')):
            raise ValueError('participant documentation missing')
        if normalized in ids or person['role'] != role or (role == 'expert' and not person['background']):
            raise ValueError('invalid panel')
        ids[normalized] = name
    return set(ids.values())


def blind_cases(records, runs):
    bank = {r['id']: r for r in records if r['split'] == 'dev'}
    cases = {}
    for run in runs.values():
        for row in run['phases']['initial'] + run['phases']['updated']:
            r = bank[row['id']]
            case = digest([r['sha256'], row['raw']['score']])
            cases[case] = dict(id=r['id'], work=r['work'], score=row['raw']['score'], audit=row['audit'])
    return cases


def confusion(rows):
    result = {}
    for truth, name in [(1, 'sensitivity'), (0, 'specificity')]:
        group = [auto for auto, label in rows if label == truth]
        result[name] = proportion(sum(v == truth for v in group), len(group))
    return result


def sharp_bounds(resolved, unresolved):
    result = {}
    for truth, name in [(1, 'sensitivity'), (0, 'specificity')]:
        group = [auto for auto, label in resolved if label == truth]
        n, correct = len(group), group.count(truth)
        matches = unresolved.count(truth)
        misses = len(unresolved) - matches
        lower = correct / (n + misses) if n + misses else (1.0 if matches else None)
        upper = (correct + matches) / (n + matches) if n + matches else (0.0 if misses else None)
        result[name] = dict(lower=lower, upper=upper, undefined_possible=n == 0)
    return result


def f1(rows, works):
    counts = defaultdict(lambda: defaultdict(Counter))
    for (actual, expected), work in zip(rows, works, strict=True):
        for value in actual | expected:
            kind = 'tp' if value in actual and value in expected else 'fp' if value in actual else 'fn'
            counts[value[0]][work][kind] += 1
    sources = sorted(set(works))
    per_rule = {}
    for name, groups in sorted(counts.items()):
        table = np.array([[groups[s][k] for k in ('tp','fp','fn')] for s in sources])
        tp, fp, fn = table.sum(0).tolist()
        support = int(np.count_nonzero(table.sum(1)))
        draws = []
        if support >= 2:
            rng = np.random.default_rng(214)
            n = len(sources)
            for start in range(0, 5000, 128):
                weights = rng.multinomial(n, np.ones(n)/n, min(128, 5000-start))
                hits, extra, missed = (weights @ table).T
                den = 2*hits+extra+missed
                draws.extend(np.divide(2*hits, den, out=np.full(len(den), np.nan), where=den>0))
        per_rule[name] = dict(tp=tp, fp=fp, fn=fn, f1=2*tp/(2*tp+fp+fn), sources=support,
                              ci=interval(draws), precision=proportion(tp, tp+fp), recall=proportion(tp, tp+fn))
    return dict(per_rule=per_rule, cases=len(rows), works=len(sources),
                macro=float(np.mean([v['f1'] for v in per_rule.values()])) if per_rule else None)


def registered_cases(cases, samples):
    if set(samples) != {'primary', 'natural', 'diagnostic'}:
        raise ValueError('missing or unknown expert sample')
    index = {(case['id'], lineage):key for key, case in cases.items() for lineage in case['lineages']}
    selections, works = {}, {}
    for sample, records in samples.items():
        if not isinstance(records, list) or not records:
            raise ValueError('empty expert sample')
        for record in records:
            key = index.get((record['id'], record['lineage']))
            if key is None or key in selections:
                raise ValueError('missing or duplicate registered response')
            if works.setdefault(cases[key]['work'], sample) != sample:
                raise ValueError('expert samples share a source')
            selections[key] = sample
    return selections


def experts(data, cases, samples=None):
    selections = registered_cases(cases, samples) if samples is not None else None
    members = panel(data['panel'], 'expert')
    seen, ratings, resolved, unresolved, categories, locations = set(), [], [], [], [], []
    resolved_works, natural, diagnostic_works, primary = [], [], [], set()
    natural_unresolved, diagnostic_unresolved = 0, 0
    for row in data['judgments']:
        name = row['case']
        if name not in cases or name in seen or row.get('blind') is not True:
            raise ValueError('unknown, duplicate or unblinded case')
        if row.get('independent') is not True:
            raise ValueError('independent expert judgment required')
        seen.add(name)
        votes = row['votes']
        if set(votes)-members or len(votes) < 3 or any(type(v) is not int or v not in (0,1) for v in votes.values()):
            raise ValueError('invalid independent votes')
        sample = row.get('sample', 'primary' if selections is None else None)
        if sample not in ('primary', 'natural', 'diagnostic'):
            raise ValueError('unknown expert sample')
        if selections is not None and selections.get(name) != sample:
            raise ValueError('incomplete or misassigned formal judgment')
        if sample == 'primary':
            primary.add(name)
            ratings.append(list(votes.values()))
        audit = cases[name]['audit']
        if row['decision'] is None:
            if sample == 'natural':
                natural_unresolved += 1
            elif sample == 'primary':
                unresolved.append(audit['success'])
            else:
                diagnostic_unresolved += 1
            continue
        if type(row['decision']) is not int or row['decision'] not in (0, 1) or not row['adjudication']:
            raise ValueError('missing adjudication')
        events = {event['id'] for voice in cases[name]['score']['voices'] for event in voice}
        if any(set(d['events'])-events for d in row['errors']):
            raise ValueError('annotation refers to an absent event')
        if sample == 'primary':
            resolved.append((audit['success'], row['decision']))
            resolved_works.append(cases[name]['work'])
            continue
        if sample == 'natural':
            natural.append(row['decision'])
            if selections is not None:
                continue
        if sample == 'diagnostic' and (row['decision'] != 0 or not row['errors']
                                       or any(not d['rule'] or not d['events'] for d in row['errors'])):
            raise ValueError('diagnostic sample requires adjudicated errors and locations')
        diagnostic_works.append(cases[name]['work'])
        actual = {(d['rule'], p['event']) for d in audit['diagnostics'] for p in d['locations']}
        expected = {(d['rule'], e) for d in row['errors'] for e in d['events']}
        categories.append(({(d['rule'],) for d in audit['diagnostics']}, {(d['rule'],) for d in row['errors']}))
        locations.append((actual, expected))
    if selections is not None and seen != set(selections):
        raise ValueError('incomplete registered expert judgments')
    grouped = {}
    for label, metric in [(1, 'sensitivity'), (0, 'specificity')]:
        pairs = [(int(a==b), s) for (a,b),s in zip(resolved,resolved_works,strict=True) if b==label]
        grouped[metric] = crossed([v for v,_ in pairs], ['panel']*len(pairs), [s for _,s in pairs], 5000, 214) if pairs else None
    return dict(panel=len(members), total=len(seen), cases=len(primary), works=len({cases[n]['work'] for n in primary}),
                natural=proportion(sum(natural), len(natural)), natural_unresolved=natural_unresolved, grouped=grouped,
                alpha=alpha(ratings), adjudicated=confusion(resolved), unresolved=len(unresolved),
                sensitivity_analysis=[confusion(resolved+[(v, t) for v in unresolved]) for t in (0, 1)],
                sharp_bounds=sharp_bounds(resolved, unresolved), diagnostic_unresolved=diagnostic_unresolved,
                category_f1=f1(categories, diagnostic_works), location_f1=f1(locations, diagnostic_works))


def relevance(targets, roster, reviews):
    groups = ('designers', 'practitioners')
    if not roster or set(roster) != set(groups) or not targets:
        return None
    if any(not isinstance(roster[g], list) or not roster[g] for g in groups):
        return None
    voters = [p for g in groups for p in roster[g]]
    identities = {identity_key(p) for p in voters}
    if None in identities or len(identities) != len(voters):
        raise ValueError('duplicate or invalid reviewer')
    if set(reviews) != targets:
        return None
    counts = {}
    for name in sorted(targets):
        votes = reviews[name]
        if (not isinstance(votes, dict) or set(votes) != set(voters)
                or any(type(v) is not bool for v in votes.values())):
            return None
        counts[name] = {g:sum(votes[p] for p in roster[g]) for g in groups}
    sizes = {g:len(roster[g]) for g in groups}
    passed = {g:{k for k, v in counts.items() if 2*v[g] > sizes[g]} for g in groups}
    return dict(n=len(targets), sizes=sizes, votes=counts,
                divided={g:sum(0 < v[g] < sizes[g] for v in counts.values()) for g in groups},
                disagreement=sorted(passed['designers'] ^ passed['practitioners']),
                external=proportion(len(passed['practitioners']), len(targets)))


def schedule(cases, members, seed):
    from itertools import combinations
    rng = np.random.default_rng(seed)
    groups = defaultdict(list)
    for name, case in sorted(cases.items()):
        groups[case['id']].append(name)
    assignments = []
    for group in groups.values():
        for a,b in combinations(group, 2):
            offset = int(rng.integers(2))
            for j, listener in enumerate(rng.permutation(sorted(members))):
                left, right = (a,b) if (j+offset)%2 else (b,a)
                assignments.append(dict(left=left, right=right, listener=str(listener)))
    rng.shuffle(assignments)
    return assignments


def listening(data, cases, runs, seed):
    members = panel(data['panel'], 'listener')
    pairs, labels, works, listeners = defaultdict(set), [], [], []
    preferences, positions, coherence = Counter(), Counter(), defaultdict(list)
    planned = None
    if 'schedule_seed' in data:
        planned = {(r['listener'], r['left'], r['right']) for r in schedule(cases, members, data['schedule_seed'])}
    if not all(data[k] for k in ('render', 'loudness', 'randomization', 'presentation')):
        raise ValueError('missing listening protocol')
    for row in data['judgments']:
        left, right = row['left'], row['right']
        pair = tuple(sorted((left, right)))
        listener = row['listener']
        if left == right or listener not in members or listener in pairs[pair] or row['preferred'] not in pair:
            raise ValueError('invalid listener or duplicate preference')
        if cases[left]['id'] != cases[right]['id'] or row.get('blind') is not True:
            raise ValueError('unmatched listening pair')
        if planned is not None:
            if (listener, left, right) not in planned:
                raise ValueError('listening assignment changed')
            planned.remove((listener, left, right))
        pairs[pair].add(listener)
        preferences[pair] += int(row['preferred'] == pair[0])
        positions[pair] += int(left == pair[0])
        if 'coherence' in row:
            if set(row['coherence']) != set(pair):
                raise ValueError('two coherence ratings required')
            for name, rating in row['coherence'].items():
                if type(rating) is not int or not 1 <= rating <= 5:
                    raise ValueError('coherence must use the 1 to 5 scale')
                coherence[name].append(rating)
        labels.append(int(row['preferred'] == left))
        listeners.append(listener)
        works.append(cases[left]['work'])
    observed = [dict(first=p[0], second=p[1], first_on_left=positions[p],
                     prefer_first=proportion(preferences[p], len(ids))) for p,ids in sorted(pairs.items())]
    return dict(panel=len(members), pairs=len(pairs), minimum=min(map(len, pairs.values()), default=0),
                unreturned=len(planned) if planned is not None else None, preferences=observed,
                balanced=all(abs(2*positions[p]-len(ids))<=1 for p,ids in pairs.items()),
                coherence={key:dict(n=len(v), mean=float(np.mean(v))) for key,v in coherence.items()},
                left_preference=crossed(labels, listeners, works, runs, seed) if labels else None)
