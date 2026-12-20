import argparse
from collections import defaultdict
from pathlib import Path

from ..study import run
from ..study_corpus import SEEDS
from .calibration import analyze
from .pilot import read, save
from .simulate import SCENARIOS, summarize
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


def pool(files):
    groups = defaultdict(dict)
    for path in files:
        data = read(path)
        design = data['design']
        if data['kind'] != 'simulation' or design['scenario'] not in SCENARIOS or design['model'] not in ('rasch','2pl'):
            raise ValueError('invalid simulation archive')
        key = tuple(design[k] for k in ('model','models','items','nodes','scenario'))
        seeds = list(range(design['seed'], design['seed']+design['runs']))
        if not seeds or seeds != [r['seed'] for r in data['trials']] or set(seeds) & groups[key].keys():
            raise ValueError('duplicate or missing simulation seeds')
        groups[key].update(zip(seeds, data['trials'], strict=True))
    results = defaultdict(dict)
    for key, rows in groups.items():
        results[key[:-1]][key[-1]] = summarize([rows[s] for s in sorted(rows)], key[0], key[-1])
    reports = []
    for (model, n, p, nodes), scenarios in results.items():
        normal = scenarios.get('normal', {})
        alerts = {}
        for scenario in ('testlet','multidimensional','mixture','extreme'):
            rows = groups.get((model, n, p, nodes, scenario), {})
            if rows and normal and all(k+'_q95' in normal for k in ('max_q3','root','max_infit_error')):
                detected = sum(bool(r['excluded'] or not r['stable'] or any(r[k] > normal[k+'_q95']
                               for k in ('max_q3','root','max_infit_error'))) for r in rows.values())
                alerts[scenario] = dict(detected=detected, runs=len(rows), fraction=detected/len(rows))
        complete = all(scenarios.get(k, {}).get('repetitions',0) >= 500 for k in SCENARIOS)
        recovered = complete and all(scenarios[k]['recovery'] for k in ('normal','missing'))
        reports.append(dict(model=model, models=n, items=p, nodes=nodes, complete=complete,
                            recovery=recovered, scenarios=scenarios, alerts=alerts))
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
    parser.add_argument('--historical', type=Path)
    parser.add_argument('--available', type=int, default=3)
    parser.add_argument('--seconds', type=float, default=5.)
    parser.add_argument('--bytes', type=int, default=8192)
    parser.add_argument('--discordance', type=float, default=.3)
    parser.add_argument('--comparisons', type=int, default=3)
    args = parser.parse_args()
    simulations = pool(args.simulation or [])
    sizes = [(6,400,6),(6,800,6),(60,400,6),(240,400,6),(240,400,12),(600,400,12)]
    data = dict(simulations=simulations,
                budget=budget(args.available, sizes, args.seconds, args.bytes, args.comparisons, args.discordance),
                cost_assumptions=dict(bytes_per_response=args.bytes, seconds_per_response=args.seconds),
                historical=historical(args.historical) if args.historical else None)
    print(save(args.output, data))


if __name__ == '__main__':
    main()
