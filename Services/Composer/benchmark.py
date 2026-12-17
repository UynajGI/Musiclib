from __future__ import annotations

import argparse
from datetime import datetime, timezone
from importlib.metadata import PackageNotFoundError, version
import json
import platform
import subprocess
import sys
from time import perf_counter
from pathlib import Path

from . import composer as c
from .generator import solve
from .generator_plan import Note, Plan
from .generator_rules import music_rule

PROFILE = 'composer-scale-v1'
SIZES = ((8,2),(32,4),(128,16),(512,32))
DEPENDENCIES = ('mido','z3-solver','pytest')


def build_case(bars, voices, seed):
    if type(bars) is not int or type(voices) is not int or bars < 1 or voices < 1 or type(seed) is not int:
        raise ValueError('positive bars, voices and integer seed required')
    names = [f'v{i:02d}' for i in range(voices)]
    low = {part: 48 + ((seed + i * 3) % 8) * 2 for i,part in enumerate(names)}
    plan = Plan(key='C major',meter=(4,4),sections=[('whole',bars)],
                parts={part:(pitch,pitch+2) for part,pitch in low.items()})
    for part,pitch in low.items():
        plan = plan.line(part,[Note([pitch,pitch+2],4) for _ in range(bars)])
        plan = plan.require(music_rule('profile-'+part,'pitch',part,allowed=[pitch,pitch+2]))
    return plan


def _revision():
    try:
        root = Path(__file__).resolve().parents[2]
        return subprocess.run(['git','-C',str(root),'rev-parse','HEAD'],capture_output=True,text=True,check=True).stdout.strip()
    except (OSError,subprocess.CalledProcessError):
        return None


def _dependencies():
    result = {}
    for name in DEPENDENCIES:
        try:
            result[name] = version(name)
        except PackageNotFoundError:
            result[name] = None
    return result


def run(*,sizes=SIZES,repeats=10,seed=0,max_nodes=50000,timeout_ms=120000):
    if type(repeats) is not int or repeats < 1 or type(seed) is not int or max_nodes < 1 or timeout_ms < 1:
        raise ValueError('positive repeat and budget values required')
    sizes=tuple(tuple(row) for row in sizes)
    if not sizes or any(len(row)!=2 or any(type(x)!=int or x<1 for x in row) for row in sizes):
        raise ValueError('one or more positive BARSxVOICES sizes required')
    cases=[]
    for bars,voices in sizes:
        plan_rows=[]
        for offset in range(repeats):
            case_seed=seed+offset
            plan=build_case(bars,voices,case_seed)
            started=perf_counter()
            try:
                result=solve(plan,seed=case_seed,max_nodes=max_nodes,max_solutions=1,timeout_ms=timeout_ms)
                row=dict(status='feasible' if result.feasible else result.record['status'],
                         search_status=result.record['status'],stop=result.record['stop'],nodes=result.record['nodes'],
                         elapsed_s=round(perf_counter()-started,6),first_feasible_s=result.metrics['first_feasible_s'],
                         peak_bytes=result.metrics['peak_bytes'],complete=len(result.record['complete']),
                         score_sha256=c.digest(result.candidates[0].score) if result.candidates else None,
                         evidence=result.candidates[0].evidence['status'] if result.candidates else None)
            except Exception as error:
                row=dict(status='error',stop=type(error).__name__,error=str(error),elapsed_s=round(perf_counter()-started,6))
            plan_rows.append(dict(seed=case_seed,plan_sha256=c.digest(plan.data),result=row))
        elapsed=sorted(row['result']['elapsed_s'] for row in plan_rows)
        p95=elapsed[min(len(elapsed)-1,(95*len(elapsed)+99)//100-1)]
        cases.append(dict(bars=bars,voices=voices,events=bars*voices,requested=repeats,completed=len(plan_rows),
                          p95_elapsed_s=p95,runs=plan_rows))
    return dict(schema='musiclib-composer-benchmark-v1',profile=PROFILE,
                recorded_at=datetime.now(timezone.utc).isoformat(),revision=_revision(),
                environment=dict(python=sys.version,platform=platform.platform(),processor=platform.processor(),
                                 cpu_count=__import__('os').cpu_count(),dependencies=_dependencies()),
                configuration=dict(seed=seed,repeats=repeats,max_nodes=max_nodes,timeout_ms=timeout_ms,
                                   sizes=[dict(bars=b,voices=v) for b,v in sizes],
                                   task='fixed-duration pitch-domain assignment with independent hard pitch rules'),
                cases=cases)


def main(argv=None):
    parser=argparse.ArgumentParser(prog='python -m Services.Composer.benchmark')
    parser.add_argument('--output',required=True)
    parser.add_argument('--repeats',type=int,default=10)
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--max-nodes',type=int,default=50000)
    parser.add_argument('--timeout-ms',type=int,default=120000)
    parser.add_argument('--sizes',nargs='*',default=[f'{b}x{v}' for b,v in SIZES])
    args=parser.parse_args(argv)
    sizes=[]
    for value in args.sizes:
        try:
            bars,voices=map(int,value.lower().split('x'))
        except (ValueError,TypeError) as error:
            parser.error(f'invalid size {value}: expected BARSxVOICES')
        sizes.append((bars,voices))
    report=run(sizes=sizes,repeats=args.repeats,seed=args.seed,max_nodes=args.max_nodes,
               timeout_ms=args.timeout_ms)
    target=Path(args.output)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return 0 if all(row['result']['status']=='feasible' for case in report['cases'] for row in case['runs']) else 1


if __name__=='__main__':
    raise SystemExit(main())
