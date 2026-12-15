from copy import deepcopy
from fractions import Fraction
import json
import math
import platform
import sys
import time
import tracemalloc

if __package__:
    from . import composer as c, release
else:
    import composer as c
    import release


MATERIALS = [[74,78,76,81,79,78,76,74], [74,79,78,83,81,76,78,74]]
PARAMETERS = ['tempo', 'title', 'theme', 'width', 'weight', 'window', 'range', 'query', 'proof_version', 'program', 'inventory']
BASELINE = dict(zip(PARAMETERS, [96,'experiment',False,4,1,True,100,'input-0','v3',40,True]), count=2, timeout_ms=2000)


def piece(keys):
    return dict(version=1, voices=[[dict(id=f'input-{i}',pitch=c._pitch_from_midi(m),duration=[1,1]) for i,m in enumerate(keys)]])


def pipeline(engine, seed, material, settings, passed, metrics):
    theme = piece(material if not settings['theme'] else list(reversed(material)))
    project = c.prepare(f"D 大调弦乐四重奏，4/4 拍，32 小节，{settings['tempo']} BPM",theme)
    source = c.current(project)
    passed(source['spec']['controls']['hard'])
    spec = deepcopy(source['spec'])
    spec['controls']['preferences'].append(dict(id='prefer-D', kind='pitch_class', value=2,
        weight=settings['weight'], source=dict(kind='experiment', version=2)))
    project = c.new_project(settings['title'],source['score'],spec)
    passed([project['title'],project['current']])
    passed(c.strings.settings(spec,theme['voices'][0])['source_materials'])
    trials = c.compose(project,backend_name=engine,count=settings['count'],seed=seed,
                       width=settings['width'],timeout_ms=settings['timeout_ms'])
    metrics['candidate_count'] = len(trials)
    passed([[x['score_sha256'], x['proposal']['parameters']['decisions']] for x in sorted(trials,key=lambda t:t['candidate_id'])])
    winner = trials[0]
    selected = c.select(project,trials,winner['candidate_id'])
    passed([selected['operation']['selected'],[t['verification']['preference_costs'] for t in trials]])
    if settings['window']:
        modified = c.rewrite_middle(project)
    else:
        score = deepcopy(selected['score'])
        e = score['voices'][2][38]
        e['velocity'] -= 2
        modified = c.rewrite(project,score,writable=[dict(event_id=e['id'])])
    metrics['changed_events'] = len(modified['operation']['changed_event_ids'])
    metrics['changed_boundaries'] = len(modified['operation']['changed_boundaries'])
    metrics['invalidated'] = [field for field in ('score_sha256','spec_sha256') if selected[field] != modified[field]]
    passed(modified['operation']['changed_event_ids'])
    rules = deepcopy(modified['spec'])
    next(r for r in rules['rules'] if r['id']=='instrument-range')['ranges']['0'][1] = settings['range']
    report = c.verify(modified['score'],rules)
    if report['violations']:
        raise ValueError(json.dumps(report['violations'],ensure_ascii=False))
    passed([report['status'],report['rule_evidence']])
    passed(c.explain(modified,settings['query'])['event'])
    passed(c.generate_lean_certificate(project,settings['proof_version']))
    parts = deepcopy(c.instruments(modified))
    parts[0]['program'] = settings['program']
    passed(c.export_score(modified['score'],'midi',c.tempo(modified),parts=parts).hex())
    files = release.freeze(project)
    if not settings['inventory']:
        files.pop('score.mid')
    c.replay_delivery(files)
    passed(sorted(files))


def run(engine,seed,keys,parameters):
    checks, seconds = [], []
    metrics = dict(candidate_count=0)
    def passed(value):
        nonlocal previous
        checks.append(c.digest(value))
        now = time.perf_counter()
        seconds.append(now-previous)
        previous = now
    start = previous = time.perf_counter()
    tracemalloc.start()
    error = None
    try:
        pipeline(engine,seed,keys,parameters,passed,metrics)
    except (ValueError, RuntimeError, TimeoutError) as exc:
        error = str(exc)[:500]
    finally:
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
    elapsed = time.perf_counter()-start
    return dict(engine=engine, seed=seed, theme=keys, parameters=parameters,
                checkpoints=checks, passed=len(checks)==11 and error is None,
                failed_stage=len(checks)+1 if error else None, stage_seconds=seconds,
                failed_stage_seconds=elapsed-sum(seconds) if error else None,
                budget_exhaustions=int('budget exhausted' in (error or '')),
                error=error, elapsed_seconds=elapsed, peak_python_bytes=peak, **metrics)


def information(samples):
    n = len(samples)
    k = sum(s['passed'] for s in samples)
    counts = [n] + [sum(len(s['checkpoints'])>=i for s in samples) for i in range(1,12)]
    rates = [str(Fraction(b,a)) if a else None for a,b in zip(counts,counts[1:])]
    return dict(trials=n, joint_passes=k, conditional_counts=counts, conditional_rates=rates,
                joint_frequency=str(Fraction(k,n)) if n else None,
                information_bits=-math.log2(k/n) if k else 'infinite' if n else None)


def main():
    alternate = [100,'other',True,3,2,False,95,'input-1','v2',41,False]
    samples = {engine:[run(engine,seed,theme,BASELINE) for theme in MATERIALS for seed in (17,18)]
               for engine in ('rule','constraint')}
    base = samples['rule'][0]
    if not base['passed']:
        raise RuntimeError(base['error'])
    effects = {}
    for name,value in zip(PARAMETERS,alternate):
        trial = run('rule',17,MATERIALS[0],{**BASELINE,name:value})
        changed = [i for i,(a,b) in enumerate(zip(base['checkpoints'],trial['checkpoints']),1) if a != b]
        if trial['failed_stage']:
            changed.append(trial['failed_stage'])
        effects[name] = dict(value=value, changed=changed, error=trial['error'], trial=trial)
    failures = [run('rule',17,MATERIALS[0],{**BASELINE,**case}) for case in
                [dict(range=60),dict(query='missing-event'),dict(inventory=False),dict(width=0)]]
    result = dict(environment=platform.platform(), python=sys.version, baseline=BASELINE,
                  observations=samples, joint_results={e:information(s) for e,s in samples.items()},
                  parameter_effects=effects, negative_controls=failures,
                  scope='Python workflow through regenerated proof source and delivery; Lean, listening and synthesis excluded')
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__ == '__main__':
    main()
