import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import numpy as np
import scipy

from ..benchmark import canonical, digest, task_request
from ..study_corpus import registration
from .bank import SPLITS, item, score_response, source_graph, synthetic
from .calibration import analyze
from .learners import FAMILIES, SEVEN, generate, train
from .registry import REGISTRY

BUDGET = dict(max_seconds_per_task=5, max_events=8, candidates=1, max_retries=0, tools=[], track='raw')
HELD_OUT = ("reference", "target", "ood")
PHASE_SPLITS = {"feedback": ("train",), "initial": ("dev",), "updated": ("dev",),
                "target_before": ("target",), "target_after": ("target",),
                "first": HELD_OUT, "repeat": HELD_OUT, "ood": ("ood",)}


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def save(path, data):
    with path.open('xb') as out:
        out.write(json.dumps(data, sort_keys=True, ensure_ascii=False, allow_nan=False).encode())
    return hashlib.sha256(path.read_bytes()).hexdigest()


def protocol(records, graph, tasks, seed):
    base = registration()
    return dict(schema='musiclib.benchmark.v3.pilot', seed=seed, sources=digest(records), graph=graph,
                partitions={name: t["source_split"] for name, t in tasks.items()},
                registry=REGISTRY, tasks=digest(tasks), budget=BUDGET, families=list(FAMILIES), holdout='neighbors',
                selection='dev-successes-tie-initial', feedback='duplicate-failed-train-target',
                checks=['range', 'steps', 'development', 'durations', 'locks'],
                dependencies=dict(numpy=np.__version__, scipy=scipy.__version__), baseline=base,
                code={f.name: digest(f.read_text(encoding='utf-8')) for f in sorted(Path(__file__).parent.glob('*.py'))})


def invoke(model, requests):
    payload = canonical(dict(model=model, requests=requests))
    result = subprocess.run([sys.executable, '-m', 'Services.Benchmark.v3.learners'], input=payload,
                            stdout=subprocess.PIPE, check=True, timeout=30+len(requests)*BUDGET['max_seconds_per_task'])
    return json.loads(result.stdout)


def evaluate(model, tasks, phase, saved):
    if any(t["split"] not in PHASE_SPLITS.get(phase, ()) or t["source_split"] != t["split"] for t in tasks):
        raise ValueError("task partition incompatible with phase")
    requests = [task_request(t, BUDGET) for t in tasks]
    if saved is None:
        answers = invoke(model, requests)
    else:
        answers = [row['raw'] for row in saved]
    rows = []
    for task, request, raw in zip(tasks, requests, answers, strict=True):
        score = raw['score']
        if saved is not None and digest(score) != digest(generate(model, request)):
            raise ValueError('inference replay mismatch')
        if any(type(raw[k]) is not int or raw[k] < 0 for k in ('elapsed_ns', 'cpu_ns')):
            raise ValueError('invalid timing')
        checked = score_response(task, score)
        events = sum(map(len, score['voices']))
        failure = ('timeout' if raw['elapsed_ns'] > 10**9*BUDGET['max_seconds_per_task'] else
                   'over_budget' if events > BUDGET['max_events'] else None)
        rows.append(dict(id=task["task_id"], phase=phase, split=task["split"], request=digest(request), weights=digest(model), raw=raw,
                         audit=checked, events=events, failure=failure, success=0 if failure else checked['success']))
    if saved is not None and digest(rows) != digest(saved):
        raise ValueError('rescoring mismatch')
    return rows


def experiment(records, tasks, archived, families=FAMILIES):
    for source in records:
        task = tasks[source["id"]]
        if (task["task_id"] != source["id"] or task["split"] != source["split"] or task["source_split"] != source["split"]
                or task["rights"]["content_sha256"] != source["sha256"]):
            raise ValueError("source and task partition mismatch")
    groups = {k: [tasks[s['id']] for s in records if s['split'] == k] for k in SPLITS}
    if not all(groups.values()):
        raise ValueError('all five source partitions are required')
    training = [s for s in records if s['split'] == 'train']
    validation = [task for split in HELD_OUT for task in groups[split]]
    runs = {}
    for family in families:
        phases = {}
        def run(model, phase, batch):
            saved = archived[family]['phases'][phase] if archived is not None else None
            phases[phase] = evaluate(model, batch, phase, saved)
            return phases[phase]
        initial = train(family, training)
        feedback = run(initial, 'feedback', groups['train'])
        repairs = [s for s, row in zip(training, feedback, strict=True) if not row['success']]
        updated = train(family, training+repairs)
        before = run(initial, 'initial', groups['dev'])
        after = run(updated, 'updated', groups['dev'])
        delta = [b['success']-a['success'] for a, b in zip(before, after, strict=True)]
        selected = 'updated' if sum(delta) > 0 else 'initial'
        weights = dict(initial=initial, updated=updated)
        first = run(weights[selected], 'first', validation)
        repeat = run(weights[selected], 'repeat', validation)
        runs[family] = dict(weights=weights, phases=phases, selected=selected, repairs=[s['id'] for s in repairs],
                            gained=delta.count(1), lost=delta.count(-1),
                            identical=sum(a['raw']['score'] == b['raw']['score'] for a, b in zip(first, repeat, strict=True)))
    if archived is not None and digest(runs) != digest(archived):
        raise ValueError('model training or selection mismatch')
    return runs


def pilot_calibration(records, runs):
    held = ("neighbors", "mlp")
    models = [dict(lineage=family+'-training', family=family, kind='learned', adapter=family, format='ScoreData',
                   role="validation" if family in held else "calibration") for family in runs]
    items = [dict(id=r['id'], scale='melody', source=r['work'], parent=r['parent'], form=r['split'])
             for r in records if r['split'] in ('reference', 'target')]
    ids = {i['id'] for i in items}
    outcomes = {(m['lineage'], row['id']): row['success'] for m in models
                for row in runs[m['family']]['phases']['first'] if row['id'] in ids}
    return analyze(models, items, outcomes, 5000, 23)


def prepare(records, seed, families=FAMILIES):
    if families not in (FAMILIES, SEVEN):
        raise ValueError("unsupported pilot roster")
    graph = source_graph(records)
    tasks = {s['id']: item(s) for s in records}
    profile = protocol(records, graph, tasks, seed)
    if families == SEVEN:
        profile.update(families=list(SEVEN), holdout=["neighbors", "mlp"])
    return tasks, profile


def start(root, records, seed, families=FAMILIES):
    root.mkdir(mode=0o700, parents=True, exist_ok=False)
    tasks, profile = prepare(records, seed, families)
    files = {'sources.json': save(root/'sources.json', records), 'protocol.json': save(root/'protocol.json', profile)}
    runs = experiment(records, tasks, None, families)
    files['runs.json'] = save(root/'runs.json', runs)
    files['calibration.json'] = save(root/'calibration.json', pilot_calibration(records, runs))
    return save(root/'index.json', files)


def replay(root, binding):
    if hashlib.sha256((root/'index.json').read_bytes()).hexdigest() != binding:
        raise ValueError('index mismatch')
    files = read(root/'index.json')
    if set(files) != {'sources.json', 'protocol.json', 'runs.json', 'calibration.json'}:
        raise ValueError('incomplete index')
    for name, expected in files.items():
        if hashlib.sha256((root/name).read_bytes()).hexdigest() != expected:
            raise ValueError('archive mismatch: '+name)
    records = read(root/'sources.json')
    profile = read(root/'protocol.json')
    families = tuple(profile["families"])
    tasks, current = prepare(records, profile["seed"], families)
    if digest(profile) != digest(current):
        raise ValueError('protocol mismatch')
    runs = experiment(records, tasks, read(root/"runs.json"), families)
    calibration = pilot_calibration(records, runs)
    if digest(calibration) != digest(read(root/'calibration.json')):
        raise ValueError('matrix mismatch')
    return records, tasks, runs, calibration


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('--sources', type=Path)
    parser.add_argument('--count', type=int, default=100)
    parser.add_argument('--seed', type=int, default=20261220)
    parser.add_argument('--replay')
    parser.add_argument("--families", type=int, choices=(3,7), default=3)
    args = parser.parse_args()
    if args.replay:
        records, _, runs, calibration = replay(args.root, args.replay)
        print(json.dumps(dict(sources=len(records), families=len(runs), calibration=calibration['status'])))
        return
    records = read(args.sources) if args.sources else synthetic(args.count, args.seed)
    print(start(args.root, records, args.seed, SEVEN if args.families==7 else FAMILIES))


if __name__ == '__main__':
    main()
