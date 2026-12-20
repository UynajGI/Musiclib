import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import expit

from ..benchmark import digest
from .calibration import leave_one_out
from .human import proportion
from .irt import fit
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
        index, mask, labels = block
        target = design['pairs'][index]['item_index']
    theta = rng.standard_normal(len(labels))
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
        row['pair'] = index
    if not use[target] or use.sum()<3:
        return row
    values = y[:,use]
    est = fit(values, design['model'], 61)
    if not est.converged or est.covariance is None or est.boundary.any():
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


def summarize(design, trials):
    if 'pairs' not in design:
        return scenario_rates(design, trials)
    size = len(SCENARIOS)*design['runs']
    if not design['pairs'] or len(trials)!=size*len(design['pairs']):
        raise ValueError('incomplete DIF blocks')
    rates = []
    for index in range(len(design['pairs'])):
        part = trials[index*size:(index+1)*size]
        if any(row.get('pair')!=index for row in part):
            raise ValueError('DIF pair changed')
        rates.append(scenario_rates(design, part))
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


def run_blocks(design, workers, mask, roster):
    from .blocks import describe, pair_labels, pair_plan
    block = describe(mask)
    if not block['balanced'] or design['items']!=block['items'] or len(roster)!=block['models']:
        raise ValueError('DIF block dimensions')
    pairs = pair_plan(mask, roster)
    if not pairs or design['comparisons']<len(pairs)*design['items']:
        raise ValueError('DIF comparison count')
    spec = dict(design, blocks=block, pairs=pairs, missing=True, per_group=min(r['minimum_group'] for r in pairs))
    groups = [(index, mask, pair_labels(roster,pair)) for index,pair in enumerate(pairs)]
    return execute(spec, workers, groups)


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
    groups.add_argument('--blocks',type=Path,nargs=2,metavar=('SOURCES','ROSTER'))
    parser.add_argument('--items',type=int,required=True)
    parser.add_argument('--comparisons',type=int,required=True)
    parser.add_argument('--missing',action='store_true')
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--runs',type=int,default=500)
    parser.add_argument('--seed',type=int,default=30000)
    args = parser.parse_args()
    design = {k:v for k,v in vars(args).items() if k not in ('output','workers','blocks')}
    if args.blocks:
        from .blocks import registered_blocks
        if args.missing:
            parser.error('use either fixed blocks or random missingness')
        result = run_blocks(design,args.workers,*registered_blocks(args.blocks))
    else:
        result = run(design,args.workers)
    save(args.output,result)
    print(digest(result))


if __name__ == '__main__':
    main()
