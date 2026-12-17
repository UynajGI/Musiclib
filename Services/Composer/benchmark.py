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

PROFILE = 'composer-scale-v3'
SIZES = ((8,2),(32,4),(128,16),(512,32))
DEFAULT_TASKS = ('fixed','joint')
TASKS = (*DEFAULT_TASKS,'linked')
DEPENDENCIES = ('mido','z3-solver','pytest')


def build_case(bars: int, voices: int, seed: int, task: str = 'fixed', *, incoming: tuple[int, ...] = ()) -> Plan:
    if any(type(x) is not int or x < 1 for x in (bars,voices)) or type(seed) is not int or task not in TASKS:
        raise ValueError('positive bars, voices, integer seed and known task required')
    if incoming and (task != 'linked' or len(incoming) != voices):
        raise ValueError('linked boundary requires one preceding pitch per voice')
    domains = {}
    for index in range(voices):
        n = seed + index * 3
        low = 24 + 12 * (n % 6)
        tonic = low + (0,4,7)[(n // 6) % 3]
        if task == 'joint':
            keys = [tonic,tonic+12,low+2,low+14]
        elif task == 'linked':
            keys = [tonic,tonic+2,tonic+12,tonic+14]
        else:
            keys = [tonic,tonic+2]
        domains[f'v{index:02d}'] = keys
    plan = Plan(key='C major',meter=(4,4),sections=[('whole',bars)],
                parts={part:(min(keys),max(keys)) for part,keys in domains.items()})
    if task == 'joint':
        plan = plan.harmony(['I','V'])
    for index,(part,keys) in enumerate(domains.items()):
        rows = [[Note(keys,4)]]
        if task == 'joint':
            rows.append([Note(keys,2),Note(keys,2)])
            plan = plan.require(chord_tone_on_downbeat(part))
        if task == 'linked':
            plan = plan.require(music_rule('step-'+part,'melodic',part,allowed=[2,10],modulo_octave=True))
        if incoming:
            first = [k for k in keys if (k-incoming[index])%12 in (2,10)]
            if not first:
                raise ValueError('incompatible incoming pitch')
            plan = plan.rhythm_map(part,[[[Note(first,4)]]]+[rows]*(bars-1))
        else:
            plan = plan.rhythm(part,rows)
        plan = plan.require(music_rule('profile-'+part,'pitch',part,allowed=sorted(keys)))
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


def _event_at(score, bar, voice):
    line = score['voices'][voice]
    for index,(start,_,event) in enumerate(c._time_voice(line)):
        if start == 4*bar:
            return index,event
    raise ValueError('missing benchmark downbeat')


def verify_witness(row: dict, *, legacy: bool = False) -> str:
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
    if legacy and 'whole' not in rewrite:
        return report['status']
    if rewrite.get('status') != 'passed' or not rewrite.get('whole'):
        raise ValueError('missing benchmark rewrite evidence')
    bar,voice,start = (0,0,0) if legacy else (rewrite['bar'],rewrite['voice'],rewrite['segment_start'])
    if not (0 <= start <= bar < plan.data['bars'] and 0 <= voice < len(plan.data['names'])):
        raise ValueError('invalid benchmark rewrite location')
    _,event = _event_at(witness['score'],bar,voice)
    whole = _whole_rewrite(plan,witness,rewrite['whole']['pitch'],bar,voice)
    if (rewrite.get('before') != c._midi_pitch(event['pitch'])
            or rewrite.get('after') != c._midi_pitch(whole['pitch']) or rewrite['before'] == rewrite['after']
            or event['id'] != f"{start}:{rewrite.get('event')}"
            or any(whole[k] != rewrite['whole'].get(k) for k in ('score_sha256','checked_bars','dependencies'))):
        raise ValueError('changed benchmark rewrite')
    return report['status']


def _whole_rewrite(plan,witness,pitch,bar,voice):
    from .generator import reopen
    started = perf_counter()
    score,harmony = witness['score'],witness['harmony']
    index,event = _event_at(score,bar,voice)
    voices = list(score['voices'])
    voices[voice] = list(voices[voice])
    voices[voice][index] = dict(event,pitch=pitch)
    modified = dict(score,voices=voices)
    edit = dict(score=score,harmony=harmony,rules=plan.data['rules'],parent=c.digest([score,harmony]),
                version_id=None,windows=[])
    beats = (4*bar,4*bar+c.rational(event['duration']))
    updated = reopen(plan._update(edit=edit),part=f'v{voice:02d}',beats=beats,fields=['pitch'])
    delta = recheck(updated,modified,harmony)
    elapsed = perf_counter()-started
    full_start = perf_counter()
    full = verify_plan(updated,modified,harmony)
    full_s = perf_counter()-full_start
    if (delta['report']!=full or full['status']!='passed' or delta['dependencies']['changed_events']!=[event['id']]):
        raise ValueError('whole-score incremental rewrite differs from full check')
    return dict(checked_bars=plan.data['bars'],pitch=pitch,score_sha256=full['score_sha256'],
                incremental_s=elapsed,full_s=full_s,dependencies=delta['dependencies'])


def _rewrite(segment, start, seed, max_nodes, timeout_ms, plan, witness, bar, voice, task):
    started = perf_counter()
    parent = segment.select(segment.candidates[0])
    index,event = _event_at(parent.candidate.score,bar-start,voice)
    previous = c._midi_pitch(event['pitch'])
    beat = 4*(bar-start)
    edit = parent.reopen(part=f'v{voice:02d}',beats=(beat,beat+c.rational(event['duration'])),fields=['pitch'])
    key = 'p:' + event['id']
    def prefer_change(state, variable):
        if variable != key:
            return []
        return [k for k in state['domains'][key] if k != previous and (task != 'linked' or (k-previous)%12 == 0)]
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
    pitch = candidate.score['voices'][voice][index]['pitch']
    row.update(status='passed',before=previous,after=c._midi_pitch(pitch),bar=bar,voice=voice,segment_start=start,
               incremental_s=delta['elapsed'],full_s=perf_counter()-check_start,dependencies=delta['dependencies'])
    row['whole'] = _whole_rewrite(plan,witness,pitch,bar,voice)
    return row


def _measure(plan, task, seed, max_nodes, timeout_ms, cells, row):
    data = plan.data
    voices, bars = len(data['names']),data['bars']
    size = max(1,cells//voices)
    lines: list[list[dict]] = [[] for _ in range(voices)]
    score = dict(version=1,voices=lines)
    harmony = []
    bar,voice = row['target']['bar'],row['target']['voice']
    selected = None
    started = perf_counter()
    for start in range(0,bars,size):
        count = min(size,bars-start)
        incoming = tuple(c._midi_pitch(line[-1]['pitch']) for line in lines) if start and task=='linked' else ()
        segment = plan if count==bars else build_case(count,voices,seed,task,incoming=incoming)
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
        row['segments'][-1]['incoming'] = list(incoming)
        if start <= bar < start+count:
            selected = result,start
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
    if selected is None:
        raise ValueError('missing rewrite segment')
    row['rewrite'] = _rewrite(*selected,seed,max_nodes,timeout_ms,plan,witness,bar,voice,task)


def _target(bars,voices,bar,voice):
    if type(bar)!=int or type(voice)!=int or not (-bars <= bar < bars and -voices <= voice < voices):
        raise ValueError('invalid benchmark rewrite location')
    return dict(bar=bar%bars,voice=voice%voices)


def _sample(bars,voices,task,seed,max_nodes,timeout_ms,cells,target):
    result = dict(status='error',nodes=0,segments=[],target=target)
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


def run(*,sizes=SIZES,repeats=10,seed=0,max_nodes=50000,timeout_ms=600000,tasks=DEFAULT_TASKS,cells=64,
        rewrite_bar=0,rewrite_voice=0):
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
            target = _target(bars,voices,rewrite_bar,rewrite_voice)
            rows = [_sample(bars,voices,task,seed+i,max_nodes,timeout_ms,cells,target) for i in range(repeats)]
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
    return dict(schema='musiclib-composer-benchmark-v3',profile=PROFILE,
                recorded_at=datetime.now(timezone.utc).isoformat(),revision=_revision(),
                environment=dict(python=sys.version,platform=platform.platform(),processor=platform.processor(),
                                 cpu_count=os.cpu_count(),dependencies=_dependencies()),
                configuration=dict(seed=seed,repeats=repeats,max_nodes=max_nodes,timeout_ms=timeout_ms,
                                   sizes=[dict(bars=b,voices=v) for b,v in sizes],tasks=list(tasks),cells=cells,
                                   cross_segment_dependencies=['linked: preceding pitch per voice'] if 'linked' in tasks else [],
                                   freeze='all earlier segments',rewrite_bar=rewrite_bar,rewrite_voice=rewrite_voice,
                                   rewrite='one downbeat pitch, all other fields frozen'),cases=cases)


def _verify_segments(row, task, bars, voices, cells):
    size = max(1,cells//voices)
    result = row['result']
    lines = result['witness']['score']['voices']
    for start,segment in zip(range(0,bars,size),result['segments'],strict=True):
        count = min(size,bars-start)
        preceding = tuple(c._midi_pitch(line[start-1]['pitch']) for line in lines) if task=='linked' and start else ()
        if (segment['start']!=start or segment['bars']!=count or segment['seed']!=row['seed']+start
                or segment['incoming']!=list(preceding)):
            raise ValueError('changed segment boundary')
        plan = build_case(count,voices,row['seed'],task,incoming=preceding)
        if segment['plan_sha256']!=c.digest(plan.data):
            raise ValueError('changed segment plan')


def verify_report(report: dict) -> int:
    legacy = report['profile']=='composer-scale-v2'
    version = 'v2' if legacy else 'v3'
    if (report['profile']!='composer-scale-'+version or report['schema']!='musiclib-composer-benchmark-'+version
            or not report['cases']):
        raise ValueError('invalid benchmark profile')
    config = report['configuration']
    expected = [(task,s['bars'],s['voices']) for task in config['tasks'] for s in config['sizes']]
    if [(cse['task'],cse['bars'],cse['voices']) for cse in report['cases']] != expected:
        raise ValueError('missing or changed benchmark cases')
    verified = 0
    for case,(task,bars,voices) in zip(report['cases'],expected,strict=True):
        seeds = range(config['seed'],config['seed']+config['repeats'])
        if case['requested']!=len(seeds) or [r['seed'] for r in case['runs']] != list(seeds):
            raise ValueError('missing or changed benchmark runs')
        completed = 0
        for row in case['runs']:
            result = row['result']
            if result['status']!='feasible':
                if 'witness' in result:
                    raise ValueError('inconsistent witness status')
                continue
            if not legacy:
                target = _target(bars,voices,config['rewrite_bar'],config['rewrite_voice'])
                if row['plan_sha256']!=c.digest(build_case(bars,voices,row['seed'],task).data):
                    raise ValueError('unexpected benchmark input')
                if result['target']!=target or any(result.get('rewrite',{}).get(k)!=v for k,v in target.items()):
                    raise ValueError('changed rewrite location')
                _verify_segments(row,task,bars,voices,config['cells'])
            verify_witness(row,legacy=legacy)
            completed += int(result['rewrite']['status']=='passed')
            verified += 1
        if completed!=case['completed']:
            raise ValueError('changed benchmark completion count')
    return verified


def main(argv=None):
    parser = argparse.ArgumentParser(prog='python -m Services.Composer.benchmark')
    parser.add_argument('--output')
    parser.add_argument('--verify')
    parser.add_argument('--repeats',type=int,default=10)
    parser.add_argument('--seed',type=int,default=0)
    parser.add_argument('--max-nodes',type=int,default=50000)
    parser.add_argument('--timeout-ms',type=int,default=600000)
    parser.add_argument('--cells',type=int,default=64)
    parser.add_argument('--tasks',nargs='+',choices=TASKS,default=DEFAULT_TASKS)
    parser.add_argument('--rewrite-bar',type=int,default=0)
    parser.add_argument('--rewrite-voice',type=int,default=0)
    parser.add_argument('--sizes',nargs='+',default=[f'{b}x{v}' for b,v in SIZES])
    args = parser.parse_args(argv)
    if args.verify:
        report = json.loads(Path(args.verify).read_bytes())
        verified = verify_report(report)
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
                 timeout_ms=args.timeout_ms,cells=args.cells,tasks=args.tasks,
                 rewrite_bar=args.rewrite_bar,rewrite_voice=args.rewrite_voice)
    target = Path(args.output)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text(json.dumps(report,ensure_ascii=False,separators=(',',':'))+'\n',encoding='utf-8')
    return 0 if all(case['completed']==case['requested'] for case in report['cases']) else 1


if __name__=='__main__':
    raise SystemExit(main())
