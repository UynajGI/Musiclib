import argparse
import time
from copy import deepcopy
from pathlib import Path

import numpy as np

from Services.Composer.composer import build_score
from ..benchmark import digest, task_request
from .bank import key, score_response
from .fairness import call_binding
from .native_io import encode
from .pilot import BUDGET, invoke, replay, save


def export_entry(model, task, budget, responses, selected):
    request = digest(task_request(task, budget))
    calls, scores = [], []
    for index, response in enumerate(responses):
        score = response['score']
        scores.append(score)
        call = dict(request=request, status='returned', score_sha256=digest(score), roundtrip=deepcopy(score),
                    native=encode(score, 'ScoreData'), tokens=0, cost=0,
                    elapsed_ns=response['elapsed_ns'], cpu_ns=response['cpu_ns'])
        for field in ('seed', 'invocation', 'feedback'):
            if field in response:
                call[field] = response[field]
        call['binding'] = call_binding(model, task['task_id'], budget['track'], index, call)
        calls.append(call)
    return dict(lineage=model['lineage'], id=task['task_id'], budget=budget, request=request, calls=calls,
                candidates=scores, selected=selected, lost_fields=[])


def edit(task, score, diagnostics):
    revised = deepcopy(score)
    targets = {p['event'] for d in diagnostics for p in d['locations']}
    fixed = set(task['locked_event_ids'])
    if task['task_type'] == 'continuation':
        fixed.update(e['id'] for e in task['input']['score']['voices'][0])
    low, high = task['input']['register']
    voice = revised['voices'][0]
    for i, e in enumerate(voice):
        if e['id'] in fixed or e['id'] not in targets:
            continue
        original = key(e)
        choices = range(low, high+1)
        if 'steps' in task['rules']:
            choices = [pitch for pitch in choices if all(abs(key(voice[j])-pitch) <= 2 for j in (i-1,i+1) if 0 <= j < len(voice))]
        if not choices:
            continue
        pitch = min(choices, key=lambda p:(p==original, abs(p-original),p))
        e['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
    return revised


def tracks(records, tasks, runs, seed):
    dev = [tasks[r['id']] for r in records if r['split'] == 'dev']
    budgets = dict(raw=BUDGET, sampling=dict(BUDGET, track='sampling', candidates=5),
                   feedback_repair=dict(BUDGET, track='feedback_repair', candidates=2, tools=['diagnostics']),
                   tool_assisted=dict(BUDGET, track='tool_assisted', candidates=5, tools=['hard_rule_filter']))
    rows, models = [], {}
    for family, run in runs.items():
        weights = run['weights'][run['selected']]
        model = models[family] = dict(lineage=family, weights=digest(weights))
        baseline = run['phases'][run['selected']]
        for phase in ('sampling','tool_assisted'):
            for repetition in range(2 if phase=='sampling' else 1):
                requests = [dict(task_request(t, budgets[phase]),
                                 sample_seed=int(digest([seed, phase, repetition, t['task_id'], i])[:16],16))
                            for t in dev for i in range(5)]
                answers = invoke(weights, requests)
                if len(answers) != len(requests):
                    raise ValueError('truncated sampled batch')
                for index, task in enumerate(dev):
                    draws = []
                    for j in range(index*5,index*5+5):
                        request, answer = requests[j], answers[j]
                        started = time.perf_counter_ns()
                        audit = score_response(task, answer['score'])
                        elapsed = time.perf_counter_ns()-started
                        draws.append(dict(seed=request['sample_seed'], request=digest(request), raw=answer,
                                          checker_ns=elapsed, success=audit['success'], audit=audit))
                    selected = next((j for j,d in enumerate(draws) if d['success']),0) if phase=='tool_assisted' else 0
                    elapsed = sum(d['raw']['elapsed_ns']+(d['checker_ns'] if phase=='tool_assisted' else 0) for d in draws)
                    timeout = elapsed > BUDGET['max_seconds_per_task']*10**9
                    responses = [dict(d['raw'], seed=d['seed'], invocation=d['request'],
                                      elapsed_ns=d['raw']['elapsed_ns']+(d['checker_ns'] if phase=='tool_assisted' else 0))
                                 for d in draws]
                    entry = export_entry(model, task, budgets[phase], responses, selected)
                    rows.append(dict(family=family, id=task['task_id'], phase=phase, repetition=repetition, entry=entry,
                                     draws=draws, selected=selected, elapsed_ns=elapsed, timeout=timeout,
                                     success=0 if timeout else draws[selected]['success']))
        for task, raw in zip(dev, baseline, strict=True):
            rows.append(dict(family=family, id=task['task_id'], phase='raw', success=raw['success'],
                             raw=raw['raw'], request=raw['request']))
            started = time.perf_counter_ns()
            cpu_start = time.process_time_ns()
            score = raw['raw']['score']
            first = score_response(task, score)
            candidate = edit(task, score, first['diagnostics'])
            repair = dict(score=candidate, elapsed_ns=time.perf_counter_ns()-started,
                          cpu_ns=time.process_time_ns()-cpu_start, feedback=digest(first['diagnostics']))
            elapsed = raw['raw']['elapsed_ns']+repair['elapsed_ns']
            initial = dict(raw['raw'], invocation=raw['request'])
            entry = export_entry(model, task, budgets['feedback_repair'], [initial, repair], 1)
            audit = score_response(task, candidate)
            timeout = elapsed > BUDGET['max_seconds_per_task']*10**9
            rows.append(dict(family=family, id=task['task_id'], phase='feedback_repair', initial=digest(score), entry=entry,
                             request=digest(task_request(task, budgets['feedback_repair'])), score=candidate,
                             elapsed_ns=elapsed, timeout=timeout, feedback=first['diagnostics'], audit=audit,
                             success=0 if timeout else audit['success']))
    summary = {}
    for family in runs:
        summary[family] = {}
        for phase in budgets:
            group = [r for r in rows if r['family']==family and r['phase']==phase]
            stats = dict(n=len(group), successes=sum(r['success'] for r in group))
            if phase == 'sampling':
                stats['mean_within_task_variance'] = float(np.mean([np.var([d['success'] for d in r['draws']], ddof=1) for r in group]))
                stats['sample_count'] = 5*len(group)
            summary[family][phase] = stats
    return dict(split='dev', seed=seed, budgets=budgets, models=models, rows=rows, summary=summary)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('binding')
    parser.add_argument('output', type=Path)
    parser.add_argument('--seed', type=int, default=23)
    args = parser.parse_args()
    records, tasks, runs, _ = replay(args.root, args.binding)
    result = tracks(records, tasks, runs, args.seed)
    print(save(args.output, dict(result, binding=args.binding)))


if __name__ == '__main__':
    main()
