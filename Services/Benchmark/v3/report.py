import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

from ..benchmark import digest, task_request
from .controls import controls
from .human import blind_cases, experts, listening, proportion
from .pilot import BUDGET, read, replay, save
from .statistics import crossed, icc, interval, power
from .registry import PILOT_CORE, coverage_gaps

RUNS = 5000
SEED = 214


def summarize(records, runs):
    bank = {r['id']: r for r in records}
    training_hashes = {digest(r['score']) for r in records if r['split'] == 'train'}
    rates, update = {}, {}
    for family, run in runs.items():
        rows = run['phases']['first']
        rates[family] = {}
        for split in ('reference', 'target', 'ood'):
            group = [row for row in rows if bank[row['id']]['split'] == split]
            values = [r['success'] for r in group]
            hashes = [digest([[{k:v for k,v in e.items() if k != 'id'} for e in voice] for voice in r['raw']['score']['voices']]) for r in group]
            rates[family][split] = dict(success=proportion(sum(values), len(group)), distinct=len(set(hashes)),
                                        elapsed_ns=sum(r['raw']['elapsed_ns'] for r in group),
                                        cpu_ns=sum(r['raw']['cpu_ns'] for r in group), events=sum(r['events'] for r in group),
                                        training_copies=sum(digest(r['raw']['score']) in training_hashes for r in group),
                                        errors=dict(Counter(d['rule'] for r in group for d in r['audit']['diagnostics'])))
        initial = run['phases']['initial']
        updated = run['phases']['updated']
        correct = sum(row['success'] for row in initial)
        update[family] = dict(selected=run['selected'], repaired=proportion(run['gained'], len(initial)-correct),
                              introduced=proportion(run['lost'], correct), training_repairs=len(run['repairs']),
                              paired=crossed([b['success']-a['success'] for a,b in zip(initial, updated, strict=True)],
                                             [family]*len(initial), [bank[r['id']]['work'] for r in initial], RUNS, SEED))
    return rates, update


def reliability(records, runs):
    bank = {r['id']: r for r in records}
    families, sources, strata, outcomes, differences = [], [], [], [], []
    forms = []
    for split in ('reference', 'target'):
        values = []
        for family, run in runs.items():
            row = []
            for a,b in zip(run['phases']['first'], run['phases']['repeat'], strict=True):
                r = bank[a['id']]
                if r['split'] != split:
                    continue
                families.append(family)
                sources.append(r['work'])
                strata.append(split)
                outcomes.append(a['success'])
                differences.append(b['success']-a['success'])
                row.append(a['success'])
            values.append(row)
        forms.append(np.array(values, float))
    averages = np.column_stack([v.mean(1) for v in forms])
    rng = np.random.default_rng(SEED)
    draws = []
    for _ in range(RUNS):
        rows = rng.integers(0, len(runs), len(runs))
        sampled = [v[rows][:, rng.integers(0, v.shape[1], v.shape[1])].mean(1) for v in forms]
        draws.append(icc(np.column_stack(sampled)))
    return dict(first=crossed(outcomes, families, sources, RUNS, SEED, strata),
                difference=crossed(differences, families, sources, RUNS, SEED, strata),
                family_variance=float(np.var(averages.mean(1))),
                source_variance=float(np.var(np.concatenate(forms, axis=1).mean(0))),
                repeat_difference_variance=float(np.var(differences)),
                icc=icc(averages), icc_ci=interval(draws), linked=False,
                identical=all(run['identical'] == len(run['phases']['first']) for run in runs.values()))


def coverage(records, tasks, runs):
    cells = []
    for axes in PILOT_CORE:
        matching = [r for r in records if r['kind'] == axes['task'] and r['level'] == axes['level']]
        count = Counter(r['split'] for r in matching)
        ids = {r['id'] for r in matching}
        responses = [r['success'] for run in runs.values() for r in run['phases']['first'] if r['id'] in ids]
        cells.append(dict(axes=axes, counts=dict(count), families=len(runs) if responses else 0,
                          rules=sorted({k for i in ids for k in tasks[i]['rules']}),
                          empirical_failure=1-sum(responses)/len(responses) if responses else None,
                          deficit={s:max(0,20-count[s]) for s in ('reference','target')}))
    return cells


def representativeness(records, frame):
    target = [r for r in records if r['split'] == 'target']
    real = [r for r in target if r['origin'] in ('commission', 'score')]
    counts = Counter(r['collection'] for r in real)
    report = dict(n=len(target), real=len(real), collections=dict(counts), share=len(real)/len(target),
                  maximum=max(counts.values())/len(real) if real else None)
    if frame:
        distributions = {}
        for k, values in [('task',[r['kind'] for r in target]), ('bars',['2']*len(target)), ('voices',['1']*len(target))]:
            expected = frame[k]
            if any(not 0 <= v <= 1 for v in expected.values()) or not np.isclose(sum(expected.values()), 1):
                raise ValueError('invalid application distribution')
            observed = Counter(values)
            distributions[k] = sum(abs(expected.get(i,0)-observed[i]/len(target)) for i in set(expected)|set(observed))/2
        report['total_variation'] = distributions
    return report


def dimension(metrics, missing, failures):
    return dict(status='未通过' if failures else '证据不足' if missing else '通过',
                metrics=metrics, missing=missing, failures=failures)


def build(records, tasks, runs, calibration, external):
    cases = blind_cases(records, runs)
    ratings = experts(external['experts'], cases) if 'experts' in external else None
    listens = listening(external['listening'], cases, RUNS, SEED) if 'listening' in external else None
    checks = controls(records, tasks)
    repeat = reliability(records, runs)
    rates, update = summarize(records, runs)
    cells = coverage(records, tasks, runs)
    frame = representativeness(records, external.get('frame'))
    ood = [r['accepted'] for r in checks['cases'] if r['split'] == 'ood']
    degenerate = dict(false_accepts=checks['false_accepts'], false_rejects=checks['false_rejects'], counts=checks['counts'],
                      inequivalent=checks['inequivalent'], ood=proportion(sum(ood), len(ood)))
    rows = [row for run in runs.values() for row in run['phases']['first']]
    equal = sum(r['request'] == digest(task_request(tasks[r['id']], BUDGET)) for r in rows)
    failed = [r for r in rows if not r['success']]
    traceable = sum(bool(r['audit']['diagnostics'] or r['failure']) for r in failed)
    validity_missing = ['完整规则边界与适用性样例']
    validity_errors = ['参考案例判定错误'] if any(r['actual'] != r['expected'] for r in checks['fixtures']) else []
    diagnostic_missing = ['更新后量尺差异']
    diagnostic_errors = ['定位或追溯失败'] if checks['missed_single'] or traceable != len(failed) else []
    if not ratings or ratings['cases'] < 100 or ratings['works'] < 2 or ratings['alpha'] is None:
        validity_missing.append('至少 100 个跨来源独立判定和可估计的一致性')
    else:
        if ratings['alpha'] < .8:
            validity_errors.append('裁决前一致性低于 0.80')
        if not ratings['natural']['n']:
            validity_missing.append('自然发生率样本')
        for metric, result in ratings['adjudicated'].items():
            clustered = ratings['grouped'][metric]
            if result['n'] < .3*ratings['cases'] or not clustered or not clustered['ci']:
                validity_missing.append(metric+' 分组样本不足')
            elif min(result['ci'][0], clustered['ci'][0]) < .9:
                validity_errors.append(metric+' 区间下界低于 0.90')
    if not listens or listens['minimum'] < 5:
        validity_missing.append('每对至少五名独立听众')
    for metric in ('category_f1','location_f1'):
        value = ratings[metric]['macro'] if ratings else None
        if value is None:
            diagnostic_missing.append(metric+' 独立自然错误盲标')
        elif value < .9:
            diagnostic_errors.append(metric+' 低于 0.90')
    dimensions = {
        'D1':dimension(dict(experts=ratings, listening=listens, fixtures=len(checks['fixtures'])),
                       validity_missing, validity_errors),
        'D2':dimension(repeat, ['锚题链接平行卷', '预注册子组精度'], [] if repeat['identical'] else ['确定性复测不一致']),
        'D3':dimension(calibration, ['真实独立训练谱系配额', '参数恢复与锚题复校', '留出家族预测与测量信息'], []),
        'D4':dimension(dict(cells=cells, gaps=coverage_gaps(cells)), ['其余任务、传统和规模的核心组合'],
                       ['来源配额不足'] if any(any(v['deficit'].values()) for v in cells) else []),
        'D5':dimension(frame, ['独立需求样本框与从业者审查'], ['真实来源配额不足'] if frame['share'] < .5 or len(frame['collections']) < 3 or frame['maximum'] > .4 else []),
        'D6':dimension(dict(common=equal, n=len(rows), budget=BUDGET, unsupported=0),
                       ['其余推理轨道', 'DIF 功效、归因与复验'], [] if equal == len(rows) else ['题面或预算不一致']),
        'D7':dimension(degenerate, ['独立设计的退化样本', '多声部合法对照'],
                       ['退化或变形检查失败'] if any(checks[k] for k in ('false_accepts','false_rejects','inequivalent')) else []),
        'D8':dimension(dict(components=len(records), separate_process=True), ['独立保管账户及正式提交审计'], []),
        'D9':dimension(dict(rescored=len(rows), retrained=len(runs)), ['第二环境独立复算', 'Lean 内核及公理审计'], []),
        'D10':dimension(dict(traceable=traceable, failures=len(failed), update=update,
                            single_misses=checks['missed_single'], natural=ratings), diagnostic_missing, diagnostic_errors)}
    return dict(schema='musiclib.benchmark.v3.pilot.report', dimensions=dimensions, rates=rates, controls=checks,
                eligible=all(v['status'] == '通过' for v in dimensions.values()),
                power=power(frame['n'], 1, 3, RUNS, SEED, .3), evidence=digest(external))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('binding')
    parser.add_argument('output', type=Path)
    parser.add_argument('--external', type=Path)
    parser.add_argument('--blind', action='store_true')
    parser.add_argument('--listeners', type=Path)
    parser.add_argument('--seed', type=int, default=214)
    args = parser.parse_args()
    records, tasks, runs, calibration = replay(args.root, args.binding)
    if args.listeners:
        from .human import panel, schedule
        members = panel(read(args.listeners), 'listener')
        data = dict(schedule_seed=args.seed, assignments=schedule(blind_cases(records, runs), members, args.seed))
    elif args.blind:
        if any(not r['redistribute'] for r in records if r['split'] == 'dev'):
            raise ValueError('development prompts not cleared for redistribution')
        cases = blind_cases(records, runs)
        data = [dict(case=k, request=task_request(tasks[v['id']], BUDGET), score=v['score']) for k,v in sorted(cases.items())]
    else:
        data = build(records, tasks, runs, calibration, read(args.external) if args.external else {})
        data['archive'] = args.binding
    print(save(args.output, data))


if __name__ == '__main__':
    main()
