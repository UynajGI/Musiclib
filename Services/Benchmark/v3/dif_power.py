import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import expit

from ..benchmark import digest
from .blocks import DIF_PROTOCOL, MEAN_GAPS, PROBABILITY_DIFFERENCE
from .calibration import leave_one_out
from .human import proportion
from .irt import empirical, fit
from .pilot import save
from .statistics import adjust, dif


SCENARIOS = ('null', 'uniform', 'interaction')


def effect(scenario):
    if scenario == 'null':
        return 0., 0.
    if scenario == 'uniform':
        return float(np.log(.55/.45)), 0.
    grid = np.arange(-2, 2.01, .25)
    lo, hi = 0., .9
    for _ in range(50):
        mid = (lo+hi)/2
        if abs(expit(grid*(1+mid))-expit(grid*(1-mid))).max() < .1:
            lo = mid
        else:
            hi = mid
    return 0., hi


def trial(job):
    design, scenario, seed, *block = job
    rng = np.random.default_rng(seed)
    n, p = design['per_group'], design['items']
    target = 0
    labels = np.repeat([0,1], n)
    if block:
        index, mask, labels, groups, gap = block
        target = design['pairs'][index]['item_index']
    theta = rng.standard_normal(len(labels))
    if block and gap is not None:
        theta += np.where(labels >= 0, labels-.5, 0.) * gap
    difficulty = rng.uniform(-1.5,1.5,p)
    slopes = np.ones(p) if design['model']=='rasch' else np.exp(rng.normal(0,.2,p))
    logits = (theta[:,None]-difficulty)*slopes
    offset, interaction = effect(scenario)
    selected = labels>=0
    logits[:,target] = theta+np.where(selected,2*labels-1,0)*(offset+interaction*theta)
    y = rng.binomial(1,expit(logits)).astype(float)
    if block:
        y[~mask] = np.nan
    elif design['missing']:
        y[rng.random(y.shape)<.2] = np.nan
    use = (np.nansum(y,0)>0) & (np.nansum(y,0)<np.isfinite(y).sum(0))
    row = dict(scenario=scenario, seed=seed, estimable=False, detected=False, material=False, false_discoveries=0, rejected=0)
    if block:
        row.update(pair=index, tested=0, hits=[], q=None, difference=None)
        if gap is not None:
            row.update(mean_gap=gap)
        if not use.all() or any(r['category'] != 'candidate' for r in empirical(y)):
            return row
    if not use[target] or use.sum()<3:
        return row
    values = y[:,use]
    est = fit(values, design['model'], 61)
    if not est.converged or est.covariance is None or est.boundary.any():
        return row
    if block:
        tests = dif(values, leave_one_out(est, values), groups, list(range(p)))
        focal = tests[index*p+target]
        if [focal['dimension'], focal['comparison'], focal['item']] != [
                design['pairs'][index]['dimension'], design['pairs'][index]['comparison'], target]:
            raise ValueError('DIF test order differs from roster')
        hits = [k for k, t in enumerate(tests) if t['q'] is not None and t['q'] <= .05]
        row.update(tested=sum(t['q'] is not None for t in tests), hits=hits,
                   q=focal['q'], difference=focal['matched_difference'])
        row.update(joint_outcome(design, row))
        return row
    tests = dif(values[selected], leave_one_out(est,values)[selected], {'group':labels[selected]},
                np.flatnonzero(use).tolist())
    pv = np.ones(design['comparisons'])
    for t in tests:
        if t['p'] is not None:
            pv[t['item']] = t['p']
    focal = next(t for t in tests if t['item']==target)
    hits = adjust(pv,'bh')<=.05
    row.update(estimable=focal['p'] is not None, detected=bool(hits[target]),
               material=bool(hits[target] and abs(focal['matched_difference'])>=.10),
               false_discoveries=int(hits.sum())-int(scenario!='null' and hits[target]), rejected=int(hits.sum()))
    return row


def joint_outcome(design, row):
    p, index = design['items'], row['pair']
    pair = design['pairs'][index]
    target = pair['item_index']
    q, diff, hits = row['q'], row['difference'], row['hits']
    if (type(row['tested']) is not int or not len(hits) <= row['tested'] <= design['comparisons']
            or any(type(k) is not int or not 0 <= k < design['comparisons'] for k in hits)
            or sorted(set(hits)) != hits or (q is None) != (diff is None)
            or (q is not None and not (0 <= q <= 1 and -1 <= diff <= 1 and row['tested']))):
        raise ValueError('invalid joint DIF results')
    detected = q is not None and q <= .05
    if detected != (index*p+target in hits):
        raise ValueError('inconsistent joint DIF hits')
    alternatives = set() if row['scenario'] == 'null' else {k*p+target for k in pair['alternatives']}
    return dict(estimable=q is not None, detected=detected, material=detected and abs(diff) >= .10,
                rejected=len(hits), false_discoveries=len(set(hits)-alternatives))


def stress_blocks(design):
    protocol = design.get('protocol')
    if protocol not in (None, 'joint-bh-v1', DIF_PROTOCOL):
        raise ValueError('unknown DIF protocol')
    gaps = (None,)
    if protocol == DIF_PROTOCOL:
        if (digest(design.get('mean_gaps')) != digest(MEAN_GAPS)
                or design.get('probability_difference') != PROBABILITY_DIFFERENCE):
            raise ValueError('invalid DIF stress design')
        gaps = MEAN_GAPS
    return [(index, gap) for index in range(len(design['pairs'])) for gap in gaps]


def summarize(design, trials):
    if 'pairs' not in design:
        if design.get('protocol') in ('joint-bh-v1', DIF_PROTOCOL):
            raise ValueError('missing joint DIF pairs')
        return scenario_rates(design, trials)
    blocks = stress_blocks(design)
    size = len(SCENARIOS)*design['runs']
    if not blocks or len(trials)!=size*len(blocks):
        raise ValueError('incomplete DIF blocks')
    rates = []
    for offset, (index, gap) in enumerate(blocks):
        part = trials[offset*size:(offset+1)*size]
        if any(row.get('pair')!=index or row.get('mean_gap')!=gap for row in part):
            raise ValueError('DIF pair or mean gap changed')
        if design.get('protocol') in ('joint-bh-v1', DIF_PROTOCOL):
            for row in part:
                if any(row[k] != v for k,v in joint_outcome(design, row).items()):
                    raise ValueError('inconsistent joint DIF trial')
        rate = scenario_rates(design, part)
        if gap is not None:
            rate.update(pair=index, mean_gap=gap)
        rates.append(rate)
    return dict(pairs=rates)


def scenario_rates(design, trials):
    expected = [(s,i) for s in SCENARIOS for i in range(design['seed'],design['seed']+design['runs'])]
    if [(r['scenario'],r['seed']) for r in trials] != expected:
        raise ValueError('incomplete DIF power trials')
    result = {}
    for scenario in SCENARIOS:
        rows = [r for r in trials if r['scenario']==scenario]
        rates = {k:proportion(sum(r[k] for r in rows),len(rows)) for k in ('estimable','detected','material')}
        rates['fdr'] = float(np.mean([r['false_discoveries']/max(1,r['rejected']) for r in rows]))
        rates['any_false_positive'] = proportion(sum(r['false_discoveries']>0 for r in rows),len(rows))
        result[scenario] = rates
    return result


def run(design, workers):
    return execute(design, workers, [()])


def run_blocks(design, workers, mask, roster, ids=None):
    from .blocks import joint_design, pair_labels
    if ids is None:
        ids = list(range(design['items']))
    if mask.shape != (len(roster), design['items']) or len(ids) != design['items']:
        raise ValueError('DIF block dimensions')
    plan = joint_design(mask, roster, ids)
    if plan['missing'] and not plan['blocks']['balanced']:
        raise ValueError('expected complete or balanced assignment')
    if not plan['pairs'] or design['comparisons'] != plan['comparisons']:
        raise ValueError('DIF comparison count')
    labels = {key:[m[key] for m in roster] for key in ('family','format','adapter')}
    if design.get('protocol') == 'joint-bh-v1':
        plan['protocol'] = 'joint-bh-v1'
        del plan['mean_gaps'], plan['probability_difference']
    elif design.get('protocol', DIF_PROTOCOL) != DIF_PROTOCOL:
        raise ValueError('unknown DIF protocol')
    groups = [(index, mask, pair_labels(roster, plan['pairs'][index]), labels, gap)
              for index, gap in stress_blocks(plan)]
    return execute(dict(design, **plan), workers, groups)


def execute(design, workers, groups):
    if (min(design['runs'],workers)<1 or design['per_group']<5 or design['items']<3
            or design['comparisons']<design['items'] or design['seed']<0):
        raise ValueError('invalid DIF power design')
    jobs = ((design,s,i,*g) for g in groups for s in SCENARIOS for i in range(design['seed'],design['seed']+design['runs']))
    with ProcessPoolExecutor(workers) as pool:
        rows = list(pool.map(trial,jobs))
    return dict(schema='musiclib.benchmark.v3.dif_power', design=design, trials=rows, summary=summarize(design,rows))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--model',choices=('rasch','2pl'),required=True)
    groups = parser.add_mutually_exclusive_group(required=True)
    groups.add_argument('--per-group',type=int)
    groups.add_argument('--blocks','--roster',type=Path,nargs=2,metavar=('SOURCES','ROSTER'))
    parser.add_argument('--protocol', choices=(DIF_PROTOCOL, 'joint-bh-v1'))
    parser.add_argument('--items',type=int,required=True)
    parser.add_argument('--comparisons',type=int,required=True)
    parser.add_argument('--missing',action='store_true')
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--runs',type=int,default=500)
    parser.add_argument('--seed',type=int,default=30000)
    args = parser.parse_args()
    design = {k:v for k,v in vars(args).items() if k not in ('output','workers','blocks','protocol')}
    if args.protocol:
        if not args.blocks:
            parser.error('--protocol requires --roster')
        design['protocol'] = args.protocol
    if args.blocks:
        from .blocks import registered_roster
        if args.missing:
            parser.error('use either fixed assignments or random missingness')
        result = run_blocks(design,args.workers,*registered_roster(args.blocks))
    else:
        result = run(design,args.workers)
    save(args.output,result)
    print(digest(result))


if __name__ == '__main__':
    main()
