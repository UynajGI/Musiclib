import argparse
import getpass
import hashlib
import math
import os
import platform
import re
import sys
import time
import uuid
from pathlib import Path

import numpy as np
import scipy

from ..benchmark import digest
from .human import identity_key
from .pilot import read, replay, save
from .report import build


def runtime():
    return dict(python=sys.version.split()[0], numpy=np.__version__, scipy=scipy.__version__, os=platform.platform(),
                host=digest(platform.node()), prefix=digest(str(Path(sys.prefix).resolve())),
                executable=hashlib.sha256(Path(sys.executable).read_bytes()).hexdigest())


def begin_execution():
    if hasattr(os, 'getuid'):
        import pwd
        account = pwd.getpwuid(os.getuid()).pw_name
    else:
        account = getpass.getuser()
    identity = identity_key(account)
    if identity is None:
        raise ValueError('missing execution account')
    return dict(run_id=uuid.uuid4().hex, pid=os.getpid(), account=digest(identity), started_ns=time.time_ns())


def finish_snapshot(fields, operator, environment, execution):
    record = dict(fields, operator=operator, environment=environment, runtime=runtime(),
                  execution=dict(execution, finished_ns=time.time_ns()))
    return dict(record, receipt=digest(record))


def snapshot_provenance(record):
    system, run = record.get('runtime'), record.get('execution')
    if not isinstance(system, dict) or not isinstance(run, dict) or not record.get('receipt'):
        return 'missing'
    if (any(identity_key(system.get(k)) is None for k in ('python', 'numpy', 'scipy', 'os'))
            or any(not isinstance(v, str) or not re.fullmatch('[0-9a-f]{64}', v)
                   for v in (system.get('host'), system.get('prefix'), system.get('executable'), run.get('account')))
            or not isinstance(run.get('run_id'), str) or not re.fullmatch('[0-9a-f]{32}', run['run_id'])
            or any(type(run.get(k)) is not int or run[k] <= 0 for k in ('pid', 'started_ns', 'finished_ns'))):
        return 'missing'
    if (run['finished_ns'] <= run['started_ns']
            or digest({k:v for k,v in record.items() if k != 'receipt'}) != record['receipt']):
        return 'mismatch'
    return 'verified'


def snapshot(root, binding, operator, environment, external):
    if identity_key(operator) is None or identity_key(environment) is None:
        raise ValueError('operator and environment required')
    execution = begin_execution()
    records, tasks, runs, calibration = replay(root, binding)
    report = build(records, tasks, runs, calibration, external)
    discrete = {family: dict(selected=run['selected'], weights=digest(run['weights']),
                             results={phase:[[r['id'],r['success'],r['audit']['score_hash']] for r in rows]
                                      for phase,rows in run['phases'].items()}) for family,run in runs.items()}
    fields = dict(binding=binding, discrete=digest(discrete), evidence=digest(external), report=report)
    return finish_snapshot(fields, operator, environment, execution)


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
    if len(snapshots) != 2 or any(snapshot_provenance(s) != 'verified' for s in snapshots):
        return False, 1e-6
    locations = {(s['runtime']['host'], s['runtime']['prefix']) for s in snapshots}
    accounts = {s['execution']['account'] for s in snapshots}
    runs = {s['execution']['run_id'] for s in snapshots}
    separate = len(environments - {None}) == len(locations) == len(runs) == 2
    independent = separate and len(operators - {None}) == len(accounts) == 2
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
