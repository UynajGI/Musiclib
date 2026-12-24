import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from itertools import repeat
from pathlib import Path

import numpy as np

from .irt import fit
from .simulate import generate, residual_statistics, summarize

MODELS, ITEMS, NODES = 240, 100, 61
PENALTIES = (0, 1, 4)
SCENARIOS = ('normal', 'missing')


def _estimate(seed, y, theta, b, a, penalty):
    row = dict(seed=seed, excluded=ITEMS-len(b), converged=False, stable=False)
    if len(b) < 3:
        return row
    est = fit(y, '2pl', NODES, regularization=penalty)
    row.update(converged=est.converged, boundary=int(est.boundary.sum()), iterations=est.iterations)
    ability, _, se = est.ability(y)
    row.update(residual_statistics(y, ability, est.b, est.a)[2])
    if not est.converged or est.covariance is None or not np.all(np.isfinite(se)):
        return row
    row['stable'] = not bool(est.boundary.any())
    b_se, loga_se = np.split(np.sqrt(est.covariance.diagonal()), 2)
    for key, error, uncertainty in (('theta', ability-theta, se), ('b', est.b-b, b_se),
                                    ('loga', np.log(est.a/a), loga_se)):
        row[key] = dict(sse=float(error@error), covered=int(np.sum(abs(error) <= 1.96*uncertainty)), n=len(error))
    return row


def paired_trial(seed, scenario):
    return paired_fit(seed, *generate(seed, MODELS, ITEMS, '2pl', scenario))


def paired_fit(seed, y, theta, b, a):
    if y.shape != (MODELS, ITEMS) or theta.shape != (MODELS,) or b.shape != a.shape or b.shape != (ITEMS,):
        raise ValueError('invalid recovery matrix or parameter dimensions')
    total = np.nansum(y, axis=0)
    keep = (total > 0) & (total < np.isfinite(y).sum(axis=0))
    matrix, b, a = y[:, keep], b[keep], a[keep]
    matrix.flags.writeable = False
    fits = {str(p): _estimate(seed, matrix, theta, b, a, p) for p in PENALTIES}
    return dict(seed=seed, excluded_indices=np.flatnonzero(~keep).tolist(), fits=fits)


def recovery(rows, scenario):
    result = summarize(rows, '2pl', scenario)
    del result['recovery']
    counts = [row['boundary'] for row in rows if 'boundary' in row]
    hits = sum(count > 0 for count in counts)
    result.update(boundary_runs=hits, boundary_rate=hits/len(rows), boundary_items=sum(counts),
                  boundary_item_rate=sum(counts)/(ITEMS*len(rows)), boundary_unavailable=len(rows)-len(counts))
    for key, size in (('theta', MODELS), ('b', ITEMS), ('loga', ITEMS)):
        estimated = result.get(key, {})
        n = size * len(rows)
        available = estimated.get('n', 0)
        covered = sum(row[key]['covered'] for row in rows if key in row)
        # Unestimated parameters count against coverage and have no defined squared error.
        result[key] = dict(n=n, available=available, unavailable=n-available, covered=covered,
                           coverage=covered/n, rmse=estimated['rmse'] if available == n else None,
                           available_rmse=estimated.get('rmse'), available_coverage=estimated.get('coverage'))
    return result


def run(seed, runs, workers):
    if seed < 0 or min(runs, workers) < 1:
        raise ValueError('invalid simulation design')
    starts = {scenario: seed+i*max(1000, runs) for i, scenario in enumerate(SCENARIOS)}
    design = dict(model='2pl', models=MODELS, items=ITEMS, nodes=NODES, penalties=list(PENALTIES),
                  seed=seed, scenario_seeds=starts, runs=runs)
    trials, summary = {}, {}
    with ProcessPoolExecutor(workers) as pool:
        for scenario, start in starts.items():
            pairs = list(pool.map(paired_trial, range(start, start+runs), repeat(scenario)))
            trials[scenario] = pairs
            summary[scenario] = {str(p): recovery([pair['fits'][str(p)] for pair in pairs], scenario)
                                 for p in PENALTIES}
    return dict(kind='penalty_recovery', formal=False, design=design, summary=summary, trials=trials)


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--seed', type=int, default=66000000)
    parser.add_argument('--runs', type=int, default=500)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args(argv)
    if args.output.exists():
        parser.error('output already exists')
    report = run(args.seed, args.runs, args.workers)
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, allow_nan=False)
    print(json.dumps(report['summary'], allow_nan=False))


if __name__ == '__main__':
    main()
