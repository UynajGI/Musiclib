import argparse
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

from ..benchmark import digest
from ..study import run
from ..study_corpus import SEEDS
from .calibration import analyze
from .pilot import read, save
from .simulate import SCENARIOS, summarize
from .simulation_audit import block_designs, collect
from .statistics import power


def historical(root):
    result = run(root, replay=True)
    dev = [r for r in read(root/'public'/'tasks.json') if r['split'] == 'dev']
    primary = [t for t in dev if t['task_type'] == 'continuation']
    rows = read(root/'public'/str(SEEDS[0])/'dev-report.json')['results']
    scores = {r['task_id']: int(r['systems'][result['selected']]['score']['reward']) for r in rows}
    models = [dict(lineage='v2', family='markov', role='calibration', kind='learned')]
    items = [dict(id=r['task_id'], parent=r['source_group'], source=r['source_group'], scale='v2', form='reference')
             for r in primary]
    report = analyze(models, items, {('v2', i['id']):scores[i['id']] for i in items}, 5000, 17)
    return dict(history=result, repeated_seeds=list(SEEDS), primary=report)


DIAGNOSTICS = ('max_q3','root','max_infit_error','ability_kurtosis_error')


def joint_limits(rows):
    stable = [r for r in rows if r['stable'] and all(k in r for k in DIAGNOSTICS)]
    if len(stable) < 20:
        return None
    values = np.array([[r[k] for k in DIAGNOSTICS] for r in stable])
    means, scales = values.mean(0), values.std(0)
    if np.any(scales == 0):
        return None
    maximum = ((values-means)/scales).max(1)
    cutoff = np.quantile(maximum, .95, method='higher')
    return dict(zip(DIAGNOSTICS, (means+cutoff*scales).tolist()))


def alarms(rows, limits, scenario):
    hits = 0
    diagnostics = 0
    for r in rows:
        observed = any(r.get(k, -np.inf)>threshold for k,threshold in limits.items())
        diagnostics += int(observed)
        hits += int(observed or (scenario=='extreme' and r['excluded']>0))
    n = len(rows)
    ci = binomtest(hits,n).proportion_ci()
    missing = sum(not all(k in r for k in limits) for r in rows)
    return dict(detected=hits, diagnostic_hits=diagnostics, runs=n, unavailable=missing,
                fraction=hits/n, ci=[float(ci.low),float(ci.high)])


def joint_null(groups, controls, key):
    rows = groups.get(key, {})
    other = controls.get(key, {})
    if rows.keys() & other.keys():
        raise ValueError(key[-1]+' threshold and independent control seeds overlap')
    ordered = [rows[s] for s in sorted(rows)]
    threshold = ordered if other else ordered[1::2]
    control = [other[s] for s in sorted(other)] if other else ordered[::2]
    limits = joint_limits(threshold)
    if not limits:
        return None, None
    result = alarms(control, limits, key[-1])
    result.update(independent=bool(other), threshold_runs=len(threshold),
                  threshold_seeds=[r['seed'] for r in threshold], control_seeds=[r['seed'] for r in control])
    return limits, result


def pool(files, independent=()):
    groups, inputs = collect(files, False)
    controls, other = collect(independent, True)
    plans = block_designs(inputs+other)
    if set(controls) - set(groups):
        raise ValueError('independent control without matching design')
    results = defaultdict(dict)
    for key, rows in groups.items():
        trials = [rows[s] for s in sorted(rows)]
        repeat = controls.get(key, {})
        results[key[:-1]][key[-1]] = dict(summarize(trials, key[0], key[-1]), trials_digest=digest(trials),
                                           control_runs=len(repeat), control_digest=digest([repeat[s] for s in sorted(repeat)]))
    reports = []
    for (model, n, p, nodes), scenarios in sorted(results.items()):
        limits, normal_report = joint_null(groups, controls, (model,n,p,nodes,"normal"))
        alerts = {}
        if limits:
            scenarios['normal']['joint_limits'] = limits
            alerts["normal"] = normal_report
        missing_limits, missing_report = joint_null(groups, controls, (model,n,p,nodes,"missing"))
        if missing_limits:
            scenarios['missing']['joint_limits'] = missing_limits
            alerts["missing"] = missing_report
        block = plans[model,n,p,nodes]
        reference_limits = missing_limits if block else limits
        if reference_limits:
            for scenario in ('testlet','multidimensional','mixture','extreme'):
                rows = groups.get((model, n, p, nodes, scenario), {})
                if rows and all(all(k in r for k in DIAGNOSTICS) for r in rows.values() if r['stable']):
                    alerts[scenario] = alarms(list(rows.values()), reference_limits, scenario)
        complete = all(scenarios.get(k, {}).get('repetitions',0) >= 500 for k in SCENARIOS)
        recovered = complete and all(scenarios[k]['recovery'] for k in ('normal','missing'))
        reports.append(dict(model=model, models=n, items=p, nodes=nodes, complete=complete,
                            recovery=recovered, scenarios=scenarios, alerts=alerts))
        if block:
            reports[-1]['blocks'] = block
    return reports


def budget(available, sizes, seconds, size, comparisons, discordance):
    if min(available, seconds, size) < 0:
        raise ValueError('negative resource')
    rows = []
    for n, items, families in sizes:
        if families > n or families < 2:
            raise ValueError('invalid family count')
        calls = n*items
        rows.append(dict(models=n, items=items, families=families, deficit=max(0,n-available),
                         calls=calls, cpu_hours=calls*seconds/3600, storage_bytes=calls*size,
                         power=power(items, n//families, comparisons, 5000, 73, discordance)))
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--simulation', nargs='+', type=Path)
    parser.add_argument('--controls', nargs='+', type=Path, default=[])
    parser.add_argument('--historical', type=Path)
    parser.add_argument('--available', type=int, default=3)
    parser.add_argument('--seconds', type=float, default=5.)
    parser.add_argument('--bytes', type=int, default=8192)
    parser.add_argument('--discordance', type=float, default=.3)
    parser.add_argument('--comparisons', type=int, default=3)
    args = parser.parse_args()
    simulations = pool(args.simulation or [], args.controls)
    sizes = [(6,400,6),(6,800,6),(60,400,6),(240,400,6),(240,400,12),(600,400,12)]
    data = dict(simulations=simulations,
                budget=budget(args.available, sizes, args.seconds, args.bytes, args.comparisons, args.discordance),
                cost_assumptions=dict(bytes_per_response=args.bytes, seconds_per_response=args.seconds),
                historical=historical(args.historical) if args.historical else None)
    print(save(args.output, data))


if __name__ == '__main__':
    main()
