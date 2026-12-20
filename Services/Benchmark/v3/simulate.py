import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.special import expit

from .irt import fit

SCENARIOS = ('normal', 'missing', 'extreme', 'mixture', 'testlet', 'multidimensional')


def generate(seed, n, p, model, scenario):
    rng = np.random.default_rng(seed)
    theta = rng.normal(size=n)
    b = np.linspace(-1.8, 1.8, p)
    a = np.exp(rng.uniform(-.4, .4, p)) if model == '2pl' else np.ones(p)
    latent = theta[:, None]
    if scenario == 'extreme':
        b[[0, -1]] = [-12, 12]
    if scenario == 'mixture':
        theta = (.35 * theta + rng.choice([-1., 1.], n)) / np.sqrt(1+.35**2)
        latent = theta[:, None]
    if scenario == 'testlet':
        latent = latent + rng.normal(0, 1.5, (n, (p+3)//4))[:, np.arange(p)//4]
    if scenario == 'multidimensional':
        latent = np.column_stack((theta, rng.normal(size=n)))[:, np.arange(p)%2]
    y = rng.binomial(1, expit(a * (latent-b))).astype(float)
    if scenario == 'missing':
        y[rng.random(y.shape) < .2] = np.nan
    return y, theta, b, a


def residual_statistics(y, theta, b, a):
    probability = expit((theta[:, None]-b)*a)
    residual = y - probability
    residual = np.nan_to_num(residual - np.nansum(residual, axis=0)/np.maximum(1, np.isfinite(y).sum(0)))
    residual /= np.maximum(np.linalg.norm(residual, axis=0), 1e-12)
    corr = residual.T @ residual
    np.fill_diagonal(corr, 0.)
    variance = probability * (1-probability)
    infit = np.nansum((y-probability)**2, axis=0) / np.maximum(1e-12, np.nansum(np.where(np.isfinite(y), variance, 0.), axis=0))
    valid = theta[np.isfinite(theta)]
    scaled = (valid-valid.mean())/max(valid.std(),1e-12) if len(valid) else np.zeros(1)
    return corr, infit, {'max_q3': float(corr.max()), 'root': float(np.linalg.eigvalsh(corr)[-1]+1),
                         'max_infit_error': float(abs(infit-1).max()),
                         'ability_kurtosis_error': float(abs(np.mean(scaled**4)-3))}


def trial(args):
    seed, n, p, model, scenario, nodes, *blocks = args
    generation = 'normal' if blocks and scenario == 'missing' else scenario
    y, theta, b, a = generate(seed, n, p, model, generation)
    if blocks and scenario != 'normal':
        y[~blocks[0]] = np.nan
    s = np.nansum(y, 0)
    keep = (s > 0) & (s < np.isfinite(y).sum(0))
    row = dict(seed=seed, excluded=int((~keep).sum()), converged=False, stable=False)
    if keep.sum() < 3:
        return row
    y = y[:, keep]
    est = fit(y, model, nodes)
    row.update(converged=est.converged, boundary=int(est.boundary.sum()), iterations=est.iterations)
    ability, _, se = est.ability(y)
    row.update(residual_statistics(y, ability, est.b, est.a)[2])
    if not est.converged or est.covariance is None or not np.all(np.isfinite(se)):
        return row
    row['stable'] = not bool(est.boundary.any())
    param_se = np.sqrt(est.covariance.diagonal())
    # Both generating and fitted scales use the same N(0,1) reference population.
    errors = [('theta', ability-theta, se), ('b', est.b-b[keep], param_se[:len(est.b)])]
    if model == '2pl':
        errors.append(('loga', np.log(est.a/a[keep]), param_se[len(est.b):]))
    for key, error, uncertainty in errors:
        row[key] = dict(sse=float(error@error), covered=int(np.sum(abs(error) <= 1.96*uncertainty)), n=len(error))
    return row


def summarize(rows, model, scenario):
    usable = [r for r in rows if 'theta' in r]
    summary = dict(repetitions=len(rows), converged=sum(r['converged'] for r in rows)/len(rows),
                   stable=sum(r['stable'] for r in rows)/len(rows), usable=len(usable),
                   excluded=sum(r['excluded'] for r in rows))
    ok = len(rows) >= 500 and min(summary['converged'], summary['stable']) >= .99 and not summary['excluded']
    for key in (['b', 'theta', 'loga'] if model == '2pl' else ['b', 'theta']):
        count = sum(r[key]['n'] for r in usable)
        if count:
            rmse = float(np.sqrt(sum(r[key]['sse'] for r in usable)/count))
            coverage = sum(r[key]['covered'] for r in usable)/count
            summary[key] = dict(n=count, rmse=rmse, coverage=coverage)
            ok = ok and rmse <= (.30 if key == 'loga' else .35) and .90 <= coverage <= .98
    for key in ('max_q3', 'root', 'max_infit_error'):
        values = [r[key] for r in rows if key in r]
        if values:
            summary[key+'_q95'] = float(np.quantile(values, .95))
    summary['recovery'] = bool(ok) if scenario in ('normal', 'missing') else None
    return summary


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--model', choices=('rasch', '2pl'), required=True)
    parser.add_argument('--scenario', choices=SCENARIOS, default='normal')
    parser.add_argument('--models', type=int, default=240)
    parser.add_argument('--items', type=int, default=60)
    parser.add_argument('--nodes', type=int, default=61)
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--runs', type=int, default=500)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--blocks', type=Path, nargs=2, metavar=('SOURCES', 'ROSTER'))
    args = parser.parse_args()
    if min(args.models, args.items) < 3 or min(args.workers, args.runs) < 1 or args.seed < 0:
        parser.error('invalid design')
    design = {k: v for k, v in vars(args).items() if k not in ('output', 'workers', 'blocks')}
    blocks = []
    if args.blocks:
        from .blocks import describe, simulation_mask
        blocks.append(simulation_mask(args.blocks, args.models, args.items))
        design['blocks'] = describe(blocks[0])
    jobs = [(seed, args.models, args.items, args.model, args.scenario, args.nodes, *blocks)
            for seed in range(args.seed, args.seed+args.runs)]
    with ProcessPoolExecutor(args.workers) as pool:
        rows = list(pool.map(trial, jobs))
    summary = summarize(rows, args.model, args.scenario)
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(dict(kind='simulation', design=design, summary=summary, trials=rows), out, allow_nan=False)
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
