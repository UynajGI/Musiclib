from __future__ import annotations

import argparse
import json
from pathlib import Path
from time import perf_counter

from . import (Note, Plan, Rest, build_score, chord_tone_on_downbeat, current, exchange,
               music_rule, recheck, solve, transform, verify_plan)
from . import composer as c
from .benchmark import _dependencies, _revision


FAMILIES = ('generate','joint','harmonize','counterpoint','continue','rewrite','transform',
            'orchestrate','accompany','meter','mode','exchange')
TONICS = ('C','Db','D','Eb','E','F','F#','G','Ab','A','Bb','B')
MODES = ('ionian','dorian','phrygian','lydian','mixolydian','aeolian','locrian')


def _make_plan(family, index):
    pitch = 60+index%12
    key = TONICS[index%12]+(' major' if index%24<12 else ' minor')
    lead = dict(lead=(pitch,pitch+7))
    params = dict(key=key,meter=(2,4),sections=[('A',1)],parts=lead)
    pair = dict(params,parts=dict(lead=(pitch,pitch+7),bass=(pitch-12,pitch-5)))
    if family=='generate':
        return Plan(**params).require(music_rule('choice','pitch','lead',allowed=[pitch,pitch+7]))
    if family=='joint':
        plan = Plan(**params).harmony(['I','V'])
        options = [Note([pitch,pitch+2],2)], [Note([pitch,pitch+2]),Note([pitch,pitch+7])]
        return plan.rhythm('lead',options).require(chord_tone_on_downbeat('lead'))
    if family=='harmonize':
        plan = Plan(**pair).line('lead',[Note(pitch),Note(pitch+2)])
        plan = plan.harmony(['I','V']).require(chord_tone_on_downbeat('lead'))
        return plan.require(chord_tone_on_downbeat('bass'))
    if family=='counterpoint':
        plan = Plan(**pair).line('lead',[Note(pitch),Note(pitch+2)])
        plan = plan.line('bass',[Note([pitch-12,pitch-7]),Note([pitch-10,pitch-5])])
        return plan.require(music_rule('consonant','vertical','lead','bass',allowed=[7,12]))
    if family in ('continue','rewrite'):
        plan = Plan(**dict(params,sections=[('A',1),('B',1)]))
        plan = plan.line('lead',[Note(pitch,2),Note([pitch+2,pitch+7],2)])
        if family=='continue':
            return plan
        result = solve(plan,max_solutions=None)
        parent = result.select(result.candidates[0])
        original = c._midi_pitch(parent.candidate.score['voices'][0][1]['pitch'])
        edit = parent.reopen(part='lead',beats=(2,4),fields=['pitch'])
        replacement = pitch+7 if original==pitch+2 else pitch+2
        return edit.require(music_rule('changed','pitch','lead',allowed=[replacement]),section='B')
    if family=='transform':
        source = [Note(pitch,id='first'),Note(pitch+2,id='second')]
        return Plan(**params).line('lead',transform(source,transpose=3,reverse=True))
    if family=='orchestrate':
        plan = Plan(**pair).line('lead',[Note(pitch),Rest()]).double('lead','bass',octaves=-1)
        return plan.ensemble({'lead':'clarinet_bb','bass':'cello'})
    if family=='accompany':
        plan = Plan(**pair).line('lead',[Note(pitch,2)])
        return plan.accompany('bass','broken')
    if family=='meter':
        plan = Plan(**dict(params,sections=[('A',2)]),pickup=[1,2],meter_changes={1:(3,4)})
        return plan.line('lead',[Note(pitch,[1,2]),Rest(),Note(pitch+2,2)])
    if family=='mode':
        steps = [0,2,4,5,7,9,11]
        offset = index%7
        degrees = {str(i):(pitch+steps[(offset+i)%7]-steps[offset])%12 for i in range(7)}
        material = build_score([[dict(pitch=pitch+(v-pitch)%12,source=dict(degree=k,mode=MODES[offset]))
                                 for k,v in degrees.items()]])
        plan = Plan(**dict(params,meter=(7,4),parts={'lead':(pitch,pitch+11)}))
        return plan.bind('lead',score=material).mode('lead',degrees=degrees,ascending=list(degrees),
                                                     descending=list(reversed(degrees)),cycle=7,landing='0')
    if family=='exchange':
        return Plan(**params).line('lead',[Note(pitch),Rest()])
    raise ValueError('unknown comparison family')


def freeze(*, variants=24, seeds=10, start=0):
    if any(type(x)!=int or x<=0 for x in (variants,seeds)) or type(start)!=int:
        raise ValueError('positive variant and seed counts required')
    problems = []
    for family in FAMILIES:
        for index in range(start,start+variants):
            plan = _make_plan(family,index)
            problems.append(dict(id=f'{family}-{index}',family=family,index=index,plan=plan.data,
                                 plan_sha256=c.digest(plan.data),seeds=list(range(seeds))))
    return dict(schema='composer-tasks-v1',problems=problems,sha256=c.digest(problems),
                source='synthetic',revision=_revision())


def _solve(problem,seed,max_nodes,timeout_ms):
    plan = Plan.restore(problem['plan'])
    result = solve(plan,seed=seed,max_nodes=max_nodes,timeout_ms=timeout_ms,max_solutions=None)
    row = dict(seed=seed,stop=result.record['stop'],status=result.record['status'],
               nodes=result.record['nodes'],peak_bytes=result.metrics['peak_bytes'],
               first_feasible_s=result.metrics['first_feasible_s'],solutions=len(result.candidates))
    if not result.feasible:
        return row
    witnesses = []
    for candidate in result.candidates:
        report = verify_plan(plan,candidate.score,candidate.harmony)
        if report['status']!='passed' or report!=candidate.evidence:
            raise ValueError('full verification mismatch')
        if plan.data['edit']:
            delta = recheck(plan,candidate.score,candidate.harmony)
            if delta['report']!=report or not delta['dependencies']['changed_events']:
                raise ValueError('invalid incremental rewrite')
        witnesses.append(dict(score=candidate.score,harmony=candidate.harmony,cost=report['exact_cost']))
    best = result.best_explored[0]
    row.update(witnesses=witnesses,first=witnesses[0],best=dict(score=best.score,harmony=best.harmony,
                                                             cost=best.evidence['exact_cost']))
    if problem['family']=='exchange':
        version = current(result.select(best).commit())
        row['exchange'] = {fmt:exchange(version,fmt)[1] for fmt in ('musicxml','midi','lilypond')}
    return row


def run(bundle, *, max_nodes=50000, timeout_ms=30000):
    if bundle['schema']!='composer-tasks-v1' or not bundle['problems'] or bundle['sha256']!=c.digest(bundle['problems']):
        raise ValueError('invalid frozen task collection')
    problems,failed = [],0
    for problem in bundle['problems']:
        if problem['plan_sha256']!=c.digest(problem['plan']) or not problem['seeds']:
            raise ValueError('missing seeds or altered task plan')
        runs = []
        for seed in problem['seeds']:
            started = perf_counter()
            try:
                row = _solve(problem,seed,max_nodes,timeout_ms)
            except Exception as error:
                row = dict(seed=seed,status='error',error=type(error).__name__,detail=str(error))
            row['elapsed_s'] = perf_counter()-started
            failed += int(row['status']!='optimal_in_domain')
            runs.append(row)
        problems.append(dict(id=problem['id'],family=problem['family'],plan_sha256=problem['plan_sha256'],runs=runs))
    return dict(schema='composer-task-results-v1',engine='Musiclib',revision=_revision(),dependencies=_dependencies(),
                max_nodes=max_nodes,timeout_ms=timeout_ms,input_sha256=bundle['sha256'],failed=failed,problems=problems)


def _indexed_runs(bundle,report):
    if report['schema']!='composer-task-results-v1' or report['input_sha256']!=bundle['sha256']:
        raise ValueError('different task collection')
    tasks = {p['id']:p for p in bundle['problems']}
    runs = {}
    for problem in report['problems']:
        task = tasks.get(problem['id'])
        if not task or task['family']!=problem['family'] or task['plan_sha256']!=problem['plan_sha256']:
            raise ValueError('unmatched task')
        for row in problem['runs']:
            key = problem['id'],row['seed']
            if key in runs or row['seed'] not in task['seeds']:
                raise ValueError('duplicate or unregistered task seed')
            runs[key] = row
    return runs


def _checked_run(plan,row):
    if row is None:
        return dict(status='missing',feasible=False)
    status = row['status']
    summary = dict(status=status,feasible=False,elapsed_s=row.get('elapsed_s'),peak_bytes=row.get('peak_bytes'),
                   first_feasible_s=row.get('first_feasible_s'),stop=row.get('stop'))
    if status not in ('optimal_in_domain','feasible','budget_exhausted'):
        return summary
    witnesses = row.get('witnesses',[])
    if not witnesses and status=='budget_exhausted':
        return summary
    if (not witnesses or row.get('first')!=witnesses[0] or row.get('best') not in witnesses
            or row.get('solutions')!=len(witnesses)):
        return dict(summary,status='invalid_witness')
    objectives = []
    try:
        for witness in witnesses:
            evidence = verify_plan(plan,witness['score'],witness['harmony'])
            if evidence['status']!='passed' or evidence['exact_cost']!=witness['cost']:
                return dict(summary,status='invalid_witness')
            objective = evidence.get('objective',[evidence['exact_cost']])
            if 'objective' in witness and witness['objective']!=objective:
                return dict(summary,status='invalid_witness')
            objectives.append(tuple(map(c.rational,objective)))
        best_index = witnesses.index(row['best'])
        if min(objectives)!=objectives[best_index]:
            return dict(summary,status='invalid_cost')
    except (KeyError,ValueError,IndexError,TypeError,ZeroDivisionError):
        return dict(summary,status='invalid_witness')
    return dict(summary,feasible=True,first_cost=row['first']['cost'],best_cost=row['best']['cost'],
                first_objective=[[v.numerator,v.denominator] for v in objectives[0]],
                best_objective=[[v.numerator,v.denominator] for v in objectives[best_index]],
                distinct=len({c.digest([w['score'],w['harmony']]) for w in witnesses}))


def pair_results(bundle,left,right):
    if bundle['sha256']!=c.digest(bundle['problems']) or not bundle['problems']:
        raise ValueError('invalid frozen task collection')
    if any(left[k]!=right[k] for k in ('max_nodes','timeout_ms')):
        raise ValueError('different solver budgets')
    a,b = _indexed_runs(bundle,left),_indexed_runs(bundle,right)
    pairs = []
    summary: dict[str, dict[str, int]] = {}
    for task in bundle['problems']:
        plan = Plan.restore(task['plan'])
        if c.digest(plan.data)!=task['plan_sha256']:
            raise ValueError('altered task plan')
        counts = summary.setdefault(task['family'],dict(requested=0,left=0,right=0,both=0))
        for seed in task['seeds']:
            key = task['id'],seed
            x,y = _checked_run(plan,a.get(key)),_checked_run(plan,b.get(key))
            common = x['feasible'] and y['feasible']
            counts['requested'] += 1
            counts['left'] += int(x['feasible'])
            counts['right'] += int(y['feasible'])
            counts['both'] += int(common)
            delta = c.rational(x['best_cost'])-c.rational(y['best_cost']) if common else None
            pairs.append(dict(id=task['id'],family=task['family'],seed=seed,left=x,right=y,
                              cost_delta=None if delta is None else [delta.numerator,delta.denominator]))
    return dict(schema='composer-pairs-v1',left=left['engine'],right=right['engine'],input_sha256=bundle['sha256'],
                left_sha256=c.digest(left),right_sha256=c.digest(right),summary=summary,pairs=pairs,
                failed=sum(1 for row in pairs if not row['left']['feasible'] or not row['right']['feasible']))


def main(argv=None):
    parser = argparse.ArgumentParser(prog='python -m Services.Composer.comparison')
    parser.add_argument('--input')
    parser.add_argument('--pair',nargs=2,metavar=('LEFT','RIGHT'))
    parser.add_argument('--output',required=True)
    parser.add_argument('--variants',type=int,default=24)
    parser.add_argument('--seeds',type=int,default=10)
    parser.add_argument('--start',type=int,default=0)
    parser.add_argument('--max-nodes',type=int,default=50000)
    parser.add_argument('--timeout-ms',type=int,default=30000)
    args = parser.parse_args(argv)
    if args.pair:
        if not args.input:
            parser.error('--pair requires a frozen --input')
        result = pair_results(*(json.loads(Path(name).read_bytes()) for name in [args.input,*args.pair]))
    elif args.input:
        result = run(json.loads(Path(args.input).read_bytes()),max_nodes=args.max_nodes,timeout_ms=args.timeout_ms)
    else:
        result = freeze(variants=args.variants,seeds=args.seeds,start=args.start)
    target = Path(args.output)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(c.canonical(result))
    return int(bool(result.get('failed')))


if __name__=='__main__':
    raise SystemExit(main())
