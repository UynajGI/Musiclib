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
    design, scenario, seed = job
    rng = np.random.default_rng(seed)
    n, p = design['per_group'], design['items']
    labels = np.repeat([0,1], n)
    theta = rng.standard_normal(2*n)
    difficulty = rng.uniform(-1.5,1.5,p)
    slopes = np.ones(p) if design['model']=='rasch' else np.exp(rng.normal(0,.2,p))
    logits = (theta[:,None]-difficulty)*slopes
    offset, interaction = effect(scenario)
    logits[:,0] = theta+(2*labels-1)*(offset+interaction*theta)
    y = rng.binomial(1,expit(logits)).astype(float)
    if design['missing']:
        y[rng.random(y.shape)<.2] = np.nan
    use = (np.nansum(y,0)>0) & (np.nansum(y,0)<np.isfinite(y).sum(0))
    row = dict(scenario=scenario, seed=seed, estimable=False, detected=False, material=False, false_discoveries=0, rejected=0)
    if not use[0] or use.sum()<3:
        return row
    values = y[:,use]
    est = fit(values, design['model'], 61)
    if not est.converged or est.covariance is None or est.boundary.any():
        return row
    tests = dif(values, leave_one_out(est,values), {'group':labels}, np.flatnonzero(use).tolist())
    pv = np.ones(design['comparisons'])
    for t in tests:
        if t['p'] is not None:
            pv[t['item']] = t['p']
    hits = adjust(pv,'bh')<=.05
    row.update(estimable=tests[0]['p'] is not None, detected=bool(hits[0]),
               material=bool(hits[0] and abs(tests[0]['matched_difference'])>=.10),
               false_discoveries=int(hits[0 if scenario=='null' else 1:].sum()), rejected=int(hits.sum()))
    return row


def summarize(design, trials):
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
    if (min(design['runs'],workers)<1 or design['per_group']<5 or design['items']<3
            or design['comparisons']<design['items'] or design['seed']<0):
        raise ValueError('invalid DIF power design')
    jobs = [(design,s,i) for s in SCENARIOS for i in range(design['seed'],design['seed']+design['runs'])]
    with ProcessPoolExecutor(workers) as pool:
        rows = list(pool.map(trial,jobs))
    return dict(schema='musiclib.benchmark.v3.dif_power', design=design, trials=rows, summary=summarize(design,rows))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--model',choices=('rasch','2pl'),required=True)
    parser.add_argument('--per-group',type=int,required=True)
    parser.add_argument('--items',type=int,required=True)
    parser.add_argument('--comparisons',type=int,required=True)
    parser.add_argument('--missing',action='store_true')
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--runs',type=int,default=500)
    parser.add_argument('--seed',type=int,default=30000)
    args = parser.parse_args()
    result = run({k:v for k,v in vars(args).items() if k not in ('output','workers')},args.workers)
    save(args.output,result)
    print(digest(result))


if __name__ == '__main__':
    main()
