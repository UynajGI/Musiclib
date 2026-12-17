from __future__ import annotations

import argparse
from datetime import datetime, timezone
from importlib.metadata import PackageNotFoundError, version
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from time import perf_counter
import tracemalloc

from . import composer as c
from .generator import solve
from .generator_check import recheck, verify_plan
from .generator_plan import Note, Plan, chord_tone_on_downbeat
from .generator_rules import music_rule

PROFILE = 'composer-scale-v2'
SIZES = ((8,2),(32,4),(128,16),(512,32))
TASKS = ('fixed','joint')
DEPENDENCIES = ('mido','z3-solver','pytest')


def build_case(bars: int, voices: int, seed: int, task: str = 'fixed') -> Plan:
    if any(type(x) is not int or x < 1 for x in (bars,voices)) or type(seed) is not int or task not in TASKS:
        raise ValueError('positive bars, voices, integer seed and known task required')
    domains = {}
    for index in range(voices):
        n = seed + index * 3
        low = 24 + 12 * (n % 6)
        step = (0,4,7)[(n // 6) % 3]
        domains[f'v{index:02d}'] = [low+step,low+step+12,low+2,low+14] if task=='joint' else [low+step,low+step+2]
    plan = Plan(key='C major',meter=(4,4),sections=[('whole',bars)],
                parts={part:(min(keys),max(keys)) for part,keys in domains.items()})
    if task == 'joint':
        plan = plan.harmony(['I','V'])
    for part,keys in domains.items():
        rows = [[Note(keys,4)]]
        if task == 'joint':
            rows.append([Note(keys,2),Note(keys,2)])
            plan = plan.require(chord_tone_on_downbeat(part))
        plan = plan.rhythm(part,rows).require(music_rule('profile-'+part,'pitch',part,allowed=sorted(keys)))
    return plan


def _revision():
    root = Path(__file__).resolve().parents[2]
    if (root / '.git').exists():
        return subprocess.run(['git','-C',str(root),'rev-parse','HEAD'],capture_output=True,text=True,check=True).stdout.strip()
    revision = os.environ.get('MUSICLIB_ARCHIVE_REVISION')
    if revision and (len(revision) != 40 or any(c not in '0123456789abcdef' for c in revision)):
        raise ValueError('MUSICLIB_ARCHIVE_REVISION requires a full Git SHA-1')
    return revision


def _process_peak_bytes():
    if sys.platform not in ('linux','darwin'):
        return None
    import resource
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return peak if sys.platform == 'darwin' else 1024*peak


def _dependencies() -> dict[str, str | None]:
    result: dict[str, str | None] = {}
    for name in DEPENDENCIES:
        try:
            result[name] = version(name)
        except PackageNotFoundError:
            result[name] = None
    return result


def verify_witness(row):
    plan = Plan.restore(row['plan'])
    if c.digest(plan.data) != row['plan_sha256']:
        raise ValueError('changed benchmark input')
    result = row['result']
    witness = result['witness']
    if c.digest(witness) != result['witness_sha256']:
        raise ValueError('changed benchmark witness')
    report = verify_plan(plan,witness['score'],witness['harmony'])
    if report['status'] != 'passed':
        raise ValueError('invalid benchmark witness')
    rewrite = result.get('rewrite',{})
    if rewrite.get('whole'):
        whole = _whole_rewrite(plan,witness,rewrite['whole']['pitch'])
        first = witness['score']['voices'][0][0]
        if (rewrite.get('status') != 'passed' or rewrite.get('before') != c._midi_pitch(first['pitch'])
                or rewrite.get('after') != c._midi_pitch(whole['pitch']) or rewrite['before'] == rewrite['after']
                or first['id'] != '0:' + str(rewrite.get('event'))
                or any(whole[k] != rewrite['whole'].get(k) for k in ('score_sha256','checked_bars','dependencies'))):
            raise ValueError('changed benchmark rewrite')
    return report['status']


def _whole_rewrite(plan,witness,pitch):
    from .generator import reopen
    started = perf_counter()
    score,harmony = witness['score'],witness['harmony']
    event = score['voices'][0][0]
    voices = list(score['voices'])
    voices[0] = [dict(event,pitch=pitch),*voices[0][1:]]
    modified = dict(score,voices=voices)
    edit = dict(score=score,harmony=harmony,rules=plan.data['rules'],parent=c.digest([score,harmony]),
                version_id=None,windows=[])
    updated = reopen(plan._update(edit=edit),part='v00',beats=(0,event['duration']),fields=['pitch'])
    delta = recheck(updated,modified,harmony)
    elapsed = perf_counter()-started
    full_start = perf_counter()
    full = verify_plan(updated,modified,harmony)
    full_s = perf_counter()-full_start
    if (delta['report']!=full or full['status']!='passed' or delta['dependencies']['changed_events']!=[event['id']]):
        raise ValueError('whole-score incremental rewrite differs from full check')
    return dict(checked_bars=plan.data['bars'],pitch=pitch,score_sha256=full['score_sha256'],
                incremental_s=elapsed,full_s=full_s,dependencies=delta['dependencies'])


def _rewrite(first, seed, max_nodes, timeout_ms, plan, witness):
    started = perf_counter()
    parent = first.select(first.candidates[0])
    event = parent.candidate.score['voices'][0][0]
    previous = c._midi_pitch(event['pitch'])
    edit = parent.reopen(part='v00',beats=(0,event['duration']),fields=['pitch'])
    key = 'p:' + event['id']
    def prefer_change(state, variable):
        return [k for k in state['domains'][key] if k != previous] if variable == key else []
    revised = solve(edit,seed=seed,max_nodes=max_nodes,max_solutions=1,timeout_ms=timeout_ms,suggest=prefer_change)
    row = dict(status=revised.record['status'],stop=revised.record['stop'],nodes=revised.record['nodes'],
               bars=edit.data['bars'],event=event['id'],elapsed_s=perf_counter()-started)
    if not revised.feasible:
        return row
    candidate = revised.candidates[0]
    delta = recheck(edit,candidate.score,candidate.harmony)
    check_start = perf_counter()
    full = verify_plan(edit,candidate.score,candidate.harmony)
    if (full['status']!='passed' or delta['report']!=full or candidate.evidence!=full
            or delta['dependencies']['changed_events']!=[event['id']]):
        raise ValueError('local rewrite differs from independent verification or changed the wrong events')
    row.update(status='passed',before=previous,after=c._midi_pitch(candidate.score['voices'][0][0]['pitch']),
               incremental_s=delta['elapsed'],full_s=perf_counter()-check_start,dependencies=delta['dependencies'])
    row['whole'] = _whole_rewrite(plan,witness,candidate.score['voices'][0][0]['pitch'])
    return row


def _measure(plan, task, seed, max_nodes, timeout_ms, cells, row):
    data = plan.data
    voices, bars = len(data['names']),data['bars']
    size = max(1,cells//voices)
    lines: list[list[dict]] = [[] for _ in range(voices)]
    score = dict(version=1,voices=lines)
    harmony = []
    first = None
    started = perf_counter()
    for start in range(0,bars,size):
        count = min(size,bars-start)
        segment = plan if count==bars else build_case(count,voices,seed,task)
        remaining = timeout_ms-int((perf_counter()-started)*1000)
        if remaining <= 0 or row['nodes'] >= max_nodes:
            row.update(status='budget_exhausted',stop='timeout' if remaining<=0 else 'max_nodes')
            return
        result = solve(segment,seed=seed+start,max_nodes=max_nodes-row['nodes'],max_solutions=1,timeout_ms=remaining)
        record = result.record
        row['segments'].append(dict(start=start,bars=count,seed=seed+start,plan_sha256=c.digest(segment.data),
                                    nodes=record['nodes'],status=record['status'],stop=record['stop'],
                                    first_feasible_s=result.metrics['first_feasible_s']))
        row.update(nodes=row['nodes']+record['nodes'],stop=record['stop'],search_status=record['status'])
        if not result.feasible:
            row['status'] = record['status']
            return
        if first is None:
            first = result
        candidate = result.candidates[0]
        for dst,src in zip(lines,candidate.score['voices'],strict=True):
            dst.extend(dict(e,id=f"{start}:{e['id']}") for e in src)
        harmony.extend(candidate.harmony)
    witness = dict(score=score,harmony=harmony)
    evidence = verify_plan(plan,score,harmony)['status']
    if evidence!='passed':
        raise ValueError('assembled witness failed verification')
    row.update(status='feasible',first_feasible_s=perf_counter()-started,evidence=evidence,
               witness=witness,witness_sha256=c.digest(witness),events_per_voice=list(map(len,lines)))
    row['rewrite'] = _rewrite(first,seed,max_nodes,timeout_ms,plan,witness)


def _sample(bars,voices,task,seed,max_nodes,timeout_ms,cells):
    result = dict(status='error',nodes=0,segments=[])
    row = dict(seed=seed,result=result)
    started = perf_counter()
    owned = not tracemalloc.is_tracing()
    if owned:
        tracemalloc.start()
    try:
        plan = build_case(bars,voices,seed,task)
        row.update(plan=plan.data,plan_sha256=c.digest(plan.data))
        _measure(plan,task,seed,max_nodes,timeout_ms,cells,result)
    except Exception as error:
        result.update(status='error',stop=type(error).__name__,error=str(error))
    finally:
        result.update(peak_bytes=tracemalloc.get_traced_memory()[1],elapsed_s=perf_counter()-started,
                      process_peak_bytes=_process_peak_bytes())
        if owned:
            tracemalloc.stop()
    return row


def _p95(values):
    values = sorted(values)
    return values[(95*len(values)+99)//100-1] if values else None


def run(*,sizes=SIZES,repeats=10,seed=0,max_nodes=50000,timeout_ms=600000,tasks=TASKS,cells=64):
    if any(type(x) is not int or x<1 for x in (repeats,max_nodes,timeout_ms,cells)) or type(seed) is not int:
        raise ValueError('positive repeat and budget values required')
    sizes = tuple(tuple(row) for row in sizes)
    tasks = tuple(tasks)
    if not sizes or any(len(row)!=2 or any(type(x)!=int or x<1 for x in row) for row in sizes):
        raise ValueError('one or more positive BARSxVOICES sizes required')
    if not tasks or set(tasks)-set(TASKS):
        raise ValueError('unknown benchmark task')
    cases = []
    for task in tasks:
        for bars,voices in sizes:
            rows = [_sample(bars,voices,task,seed+i,max_nodes,timeout_ms,cells) for i in range(repeats)]
            results = [row['result'] for row in rows]
            solved = [r for r in results if r['status']=='feasible']
            changed = [r['rewrite'] for r in solved if r['rewrite']['status']=='passed']
            cases.append(dict(task=task,bars=bars,voices=voices,events=bars*voices if task=='fixed' else None,
                              requested=repeats,completed=len(changed),failure_ratio=(repeats-len(changed))/repeats,
                              budget_ratio=sum(r['status']=='budget_exhausted' or r.get('rewrite',{}).get('status')=='budget_exhausted'
                                               for r in results)/repeats,peak_bytes=max(r['peak_bytes'] for r in results),
                              p95_elapsed_s=_p95(r['elapsed_s'] for r in results),
                              p95_first_feasible_s=_p95(r['first_feasible_s'] for r in solved),
                              p95_rewrite_s=_p95(r['elapsed_s']+r['whole']['incremental_s'] for r in changed),
                              p95_segment_rewrite_s=_p95(r['elapsed_s'] for r in changed),runs=rows))
    return dict(schema='musiclib-composer-benchmark-v2',profile=PROFILE,
                recorded_at=datetime.now(timezone.utc).isoformat(),revision=_revision(),
                environment=dict(python=sys.version,platform=platform.platform(),processor=platform.processor(),
                                 cpu_count=os.cpu_count(),dependencies=_dependencies()),
                configuration=dict(seed=seed,repeats=repeats,max_nodes=max_nodes,timeout_ms=timeout_ms,
                                   sizes=[dict(bars=b,voices=v) for b,v in sizes],tasks=list(tasks),cells=cells,
                                   cross_segment_dependencies=[],freeze='all earlier segments',
                                   rewrite='first pitch in first segment, all other fields frozen'),cases=cases)


def main(argv=None):
    parser = argparse.ArgumentParser(prog='python -m Services.Composer.benchmark')
    parser.add_argument('--output')
    parser.add_argument('--verify')
    parser.add_argument('--repeats',type=int,default=10)
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--max-nodes',type=int,default=50000)
    parser.add_argument('--timeout-ms',type=int,default=600000)
    parser.add_argument('--cells',type=int,default=64)
    parser.add_argument('--tasks',nargs='+',choices=TASKS,default=TASKS)
    parser.add_argument('--sizes',nargs='+',default=[f'{b}x{v}' for b,v in SIZES])
    args = parser.parse_args(argv)
    if args.verify:
        report = json.loads(Path(args.verify).read_bytes())
        if report['profile']!=PROFILE or not report['cases']:
            parser.error('invalid benchmark profile')
        verified = 0
        for case in report['cases']:
            for row in case['runs']:
                if row['result']['status']=='feasible':
                    verify_witness(row)
                    verified += 1
        print(json.dumps(dict(verified=verified)))
        return 0 if verified else 1
    if not args.output:
        parser.error('--output required')
    sizes = []
    for value in args.sizes:
        try:
            bars,voices = map(int,value.lower().split('x'))
        except (ValueError,TypeError):
            parser.error(f'invalid size {value}: expected BARSxVOICES')
        sizes.append((bars,voices))
    report = run(sizes=sizes,repeats=args.repeats,seed=args.seed,max_nodes=args.max_nodes,
                 timeout_ms=args.timeout_ms,cells=args.cells,tasks=args.tasks)
    target = Path(args.output)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(json.dumps(report,ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
    return 0 if all(case['completed']==case['requested'] for case in report['cases']) else 1


if __name__=='__main__':
    raise SystemExit(main())
