import argparse
import math
import platform
import sys
from pathlib import Path

import numpy as np
import scipy

from ..benchmark import digest
from .human import identity_key
from .pilot import read, replay, save
from .report import build


def runtime():
    return dict(python=sys.version.split()[0], numpy=np.__version__, scipy=scipy.__version__, os=platform.platform())


def snapshot(root, binding, operator, environment, external):
    if identity_key(operator) is None or identity_key(environment) is None:
        raise ValueError('operator and environment required')
    records, tasks, runs, calibration = replay(root, binding)
    report = build(records, tasks, runs, calibration, external)
    discrete = {family: dict(selected=run['selected'], weights=digest(run['weights']),
                             results={phase:[[r['id'],r['success'],r['audit']['score_hash']] for r in rows]
                                      for phase,rows in run['phases'].items()}) for family,run in runs.items()}
    return dict(binding=binding, operator=operator, environment=environment,
                runtime=runtime(),
                discrete=digest(discrete), evidence=digest(external), report=report)


def differences(a, b, tolerance, path):
    if type(a) is not type(b):
        yield path
    elif isinstance(a, dict):
        if a.keys() != b.keys():
            yield path
        for k in a.keys() & b.keys():
            yield from differences(a[k], b[k], tolerance, path+'/'+k)
    elif isinstance(a, list):
        if len(a) != len(b):
            yield path
        for i, (x,y) in enumerate(zip(a,b)):
            yield from differences(x, y, tolerance, path+'/'+str(i))
    elif isinstance(a, float):
        if not math.isfinite(a) or not math.isfinite(b) or abs(a-b) > tolerance:
            yield path
    elif a != b:
        yield path


def snapshot_protocol(snapshots):
    operators = {identity_key(s.get('operator')) for s in snapshots}
    environments = {identity_key(s.get('environment')) for s in snapshots}
    separate = len(environments - {None}) == 2
    independent = len(snapshots) == 2 and separate and len(operators - {None}) == 2
    return independent, 1e-4 if separate else 1e-6


def compare(first, second):
    independent, tolerance = snapshot_protocol([first, second])
    fields = ('binding','discrete','evidence','report')
    mismatches = sorted(path for k in fields for path in differences(first[k], second[k], tolerance, k))
    return dict(independent=independent, tolerance=tolerance, mismatches=mismatches,
                matches=not mismatches, snapshots=[digest(first), digest(second)])


def public_summary(snapshot):
    report = snapshot['report']
    cells = {}
    for family, groups in report['rates'].items():
        cells[family] = {split:data['success'] for split,data in groups.items() if data['success']['n'] >= 20}
    return dict(schema='musiclib.benchmark.v3.aggregate', minimum=20, binding=snapshot['binding'],
                status={k:v['status'] for k,v in report['dimensions'].items()}, rates=cells, eligible=report['eligible'])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('action', choices=('snapshot', 'compare', 'aggregate'))
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--second', type=Path)
    parser.add_argument('--binding')
    parser.add_argument('--operator')
    parser.add_argument('--environment')
    parser.add_argument('--external', type=Path)
    args = parser.parse_args()
    if args.action == 'snapshot':
        data = snapshot(args.input, args.binding, args.operator, args.environment, read(args.external) if args.external else {})
    elif args.action == 'compare':
        data = compare(read(args.input), read(args.second))
    else:
        data = public_summary(read(args.input))
    print(save(args.output, data))
    if args.action == 'compare' and not data['matches']:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
