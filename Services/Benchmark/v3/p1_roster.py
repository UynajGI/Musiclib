from collections import Counter
from copy import deepcopy

from ..benchmark import digest
from .registry import REGISTRY


ROLES = ('calibration', 'validation')
FORMS = ('reference', 'target')


def _labels(rows, fields, unique):
    for row in rows:
        if not isinstance(row, dict) or any(not isinstance(row.get(k), str) or not row[k]
                                            or row[k] != row[k].strip() for k in fields):
            raise ValueError('missing or invalid registration fields')
    for field in unique:
        if len({r[field] for r in rows}) != len(rows):
            raise ValueError('duplicate '+field)


def _forms(items, anchors):
    _labels(items, ('id', 'source', 'parent', 'form', 'scale'), ('id', 'source', 'parent'))
    if len({i['scale'] for i in items}) != 1 or {i['form'] for i in items} != set(FORMS):
        raise ValueError('expected two forms in one subscale')
    if any(i.get('source_split', i['form']) != i['form'] for i in items):
        raise ValueError('inconsistent source split')
    groups = [i.get('source_group', i['source']) for i in items]
    if any(not isinstance(g, str) or not g.strip() or g.strip() != g for g in groups) or len(set(groups)) != len(items):
        raise ValueError('invalid or duplicate source group')
    if (len(anchors) < 3 or any(not isinstance(a, str) for a in anchors) or len(set(anchors)) != len(anchors)
            or not set(anchors) <= {i['id'] for i in items if i['form'] == 'reference'}):
        raise ValueError('expected at least three distinct reference anchors')
    linked = set(anchors)
    scored = Counter(i['form'] for i in items if i['id'] not in linked)
    if any(scored[f] < 2 for f in FORMS):
        raise ValueError('each form needs at least two non-anchor items')
    return dict(scored)


def _register(roster, ids, samples, seed):
    fields = ('lineage', 'family', 'weights', 'pretraining', 'format', 'adapter', 'license', 'configuration')
    _labels(roster, fields, ('lineage', 'weights'))
    families = {role: Counter() for role in ROLES}
    for model in roster:
        if (model.get('role') not in ROLES or model['family'] == 'all' or model.get('kind') != 'learned'
                or model.get('track') != 'raw' or model.get('exposure') != 'verified'
                or type(model.get('deterministic')) is not bool):
            raise ValueError('invalid primary model registration')
        if model.pop('assigned', ids) != ids or model.get('unsupported', []) != []:
            raise ValueError('incompatible full-form assignment')
        families[model['role']][model['family']] += 1
    if not all(families.values()) or families['calibration'].keys() & families['validation'].keys():
        raise ValueError('expected two nonempty disjoint family groups')
    roster.sort(key=lambda m: (ROLES.index(m['role']), m['lineage']))
    for model in roster:
        if model['deterministic']:
            if 'retest_seeds' in model:
                raise ValueError('unexpected deterministic seeds')
            continue
        batches = [list(range(seed, seed+samples)), list(range(seed+samples, seed+2*samples))]
        if 'retest_seeds' in model and digest(model['retest_seeds']) != digest(batches):
            raise ValueError('conflicting retest seeds')
        model['retest_seeds'] = batches
        seed += 2*samples
    return families


def _gap(required, available):
    return dict(required=required, available=available, short=max(0, required-available))


def plan_retest(roster, items, anchors, *, required_calibration, required_validation, samples=5, seed=0,
                required_target_sources=400):
    quotas = dict(calibration=required_calibration, validation=required_validation)
    if any(type(n) is not int or n < 1 for n in (*quotas.values(), required_target_sources)):
        raise ValueError('expected positive resource targets')
    if type(samples) is not int or samples < 5 or type(seed) is not int or seed < 0:
        raise ValueError('expected at least five draws per round and a nonnegative seed')
    if isinstance(anchors, str):
        raise ValueError('expected anchor identifiers')
    roster, items, anchors = deepcopy(list(roster)), deepcopy(list(items)), list(anchors)
    scored = _forms(items, anchors)
    families = _register(roster, [i['id'] for i in items], samples, seed)
    scale_minimum = REGISTRY['thresholds']['independent_sources_per_scale']
    counts = Counter(i['form'] for i in items)
    resources = dict(
        lineages_per_item={role: _gap(quotas[role], sum(families[role].values())) for role in ROLES},
        families={role: _gap(n, len(families[role])) for role, n in zip(ROLES, (4, 2), strict=True)},
        parallel_validation_families=_gap(3, len(families['validation'])),
        sources={form: _gap(scale_minimum, scored[form]) for form in FORMS},
        target_design=_gap(required_target_sources, counts['target']))
    groups = {role: dict(independent_families=len(families[role]),
                         independent_lineages=sum(families[role].values()),
                         primary_observations=sum(families[role].values())*len(items)) for role in ROLES}
    primary = len(roster)*len(items)
    deterministic = sum(m['deterministic'] for m in roster)*len(items)
    extra = 2*(samples-1)*(primary-deterministic)
    calls = dict(primary=primary, retest=primary, sampling=extra, total=2*primary+extra,
                 deterministic_pairs=deterministic)
    plan = dict(schema='musiclib.benchmark.v3.p1_retest', roster=roster, items=items, anchors=anchors,
                scored=scored, rounds=2, samples=samples, seed=seed, family_lineages=families,
                groups=groups, resources=resources, calls=calls)
    return dict(plan, binding=digest(plan))


def registered_models(plan):
    if plan.get('binding') != digest({k: v for k, v in plan.items() if k != 'binding'}):
        raise ValueError('retest plan binding mismatch')
    ids = [item['id'] for item in plan['items']]
    for model in plan['roster']:
        yield dict(deepcopy(model), assigned=ids.copy())


def iter_assignments(plan):
    anchors = set(plan['anchors'])
    for model in registered_models(plan):
        binding = digest(model)
        batches = model.get('retest_seeds', [[None], [None]])
        for round_no, batch in enumerate(batches, 1):
            for draw, seed in enumerate(batch, 1):
                purpose = 'sampling' if draw > 1 else ('primary' if round_no == 1 else 'retest')
                for position, item in enumerate(plan['items']):
                    yield dict(model=binding, lineage=model['lineage'], family=model['family'], role=model['role'],
                               id=item['id'], form=item['form'], source=item['source'], parent=item['parent'],
                               anchor=item['id'] in anchors, round=round_no, draw=draw, purpose=purpose,
                               primary_observation=purpose == 'primary',
                               compare_events=model['deterministic'] and round_no == 2,
                               seed=seed, sample_seed=None if seed is None else seed*len(plan['items'])+position)


def identical_events(first, repeat):
    for row in (first, repeat):
        if (row.get('status') != 'returned' or not row.get('request') or not isinstance(row.get('score'), dict)
                or not isinstance(row['score'].get('voices'), list) or not row['score']['voices']
                or any(not isinstance(v, list) for v in row['score']['voices'])):
            raise ValueError('missing returned score for event comparison')
    if first['request'] != repeat['request']:
        raise ValueError('different retest requests')
    return digest(first['score']) == digest(repeat['score'])
