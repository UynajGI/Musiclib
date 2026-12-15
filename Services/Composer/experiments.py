from copy import deepcopy
from fractions import Fraction
import json
import math
import platform
from pathlib import Path
import sys
import time
import tracemalloc

import composer as c
import release


MATERIALS = [[74,78,76,81,79,78,76,74], [74,79,78,83,81,76,78,74]]
PARAMETERS = ['tempo', 'title', 'theme', 'width', 'weight', 'window', 'range', 'query', 'proof_version', 'program', 'inventory']


def piece(keys):
    return dict(version=1, voices=[[dict(id=f'input-{i}',pitch=c._pitch_from_midi(m),duration=[1,1]) for i,m in enumerate(keys)]])


def pipeline(engine, seed, material, settings, checkpoints):
    theme = piece(material if not settings['theme'] else list(reversed(material)))
    project = c.prepare(f"D 大调弦乐四重奏，4/4 拍，32 小节，{settings['tempo']} BPM",theme)
    source = c.current(project)
    checkpoints.append(source['spec']['controls']['hard'])
    project = c.new_project(settings['title'],source['score'],source['spec'])
    checkpoints.append([project['title'],project['current']])
    checkpoints.append(c.strings.settings(source['spec'],theme['voices'][0])['source_materials'])
    trials = c.compose(project,backend_name=engine,count=2,seed=seed,width=settings['width'],timeout_ms=2000)
    checkpoints.append([[x['score_sha256'], x['proposal']['parameters']['decisions']] for x in trials])
    for trial in trials:
        score = trial['score']
        cost = sum(1 for line in score['voices'] for e in line if c._midi_pitch(e['pitch']) % 12 != 2)
        trial['experimental_cost'] = settings['weight'] * cost
    winner = min(trials,key=lambda t:(t['experimental_cost'],t['rank']))
    checkpoints.append([winner['candidate_id'],[t['experimental_cost'] for t in trials]])
    selected = c.select(project,trials,winner['candidate_id'])
    if settings['window']:
        modified = c.rewrite_middle(project)
    else:
        score = deepcopy(selected['score'])
        e = score['voices'][2][38]
        e['velocity'] -= 2
        modified = c.rewrite(project,score,writable=[dict(event_id=e['id'])])
    checkpoints.append(modified['operation']['changed_event_ids'])
    rules = deepcopy(modified['spec'])
    next(r for r in rules['rules'] if r['id']=='instrument-range')['ranges']['0'][1] = settings['range']
    report = c.verify(modified['score'],rules)
    checkpoints.append([report['status'],report['rule_evidence']])
    if report['violations']:
        raise ValueError('range verification failed')
    checkpoints.append(c.explain(modified,settings['query'])['event'])
    checkpoints.append(c.generate_lean_certificate(project,settings['proof_version']))
    parts = deepcopy(c.instruments(modified))
    parts[0]['program'] = settings['program']
    checkpoints.append(c.export_score(modified['score'],'midi',c.tempo(modified),parts=parts).hex())
    files = release.freeze(project)
    if not settings['inventory']:
        files.pop('score.mid')
    c.replay_delivery(files)
    checkpoints.append(sorted(files))


def run(engine,seed,keys,parameters):
    checks = []
    start = time.perf_counter()
    tracemalloc.start()
    error = None
    try:
        pipeline(engine,seed,keys,parameters,checks)
    except (ValueError, RuntimeError) as exc:
        error = str(exc)[:500]
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return dict(engine=engine, seed=seed, theme=keys, width=parameters['width'],
                checkpoints=[c.digest(v) for v in checks], passed=len(checks)==11 and error is None,
                error=error, elapsed_seconds=time.perf_counter()-start, peak_python_bytes=peak)


def information(samples):
    n = len(samples)
    k = sum(s['passed'] for s in samples)
    counts = [n] + [sum(len(s['checkpoints'])>=i for s in samples) for i in range(1,12)]
    return dict(trials=n, joint_passes=k, conditional_counts=counts,
                joint_frequency=str(Fraction(k,n)) if n else None,
                information_bits=-math.log2(k/n) if k else 'infinite' if n else None)


def main():
    baseline = dict(zip(PARAMETERS,[96,'experiment',False,4,1,True,100,'input-0','v3',40,True]))
    alternate = [100,'other',True,3,2,False,95,'input-1','v2',41,False]
    samples = {engine:[run(engine,seed,theme,baseline) for theme in MATERIALS for seed in (17,18)]
               for engine in ('rule','constraint')}
    base = samples['rule'][0]
    if not base['passed']:
        raise RuntimeError(base['error'])
    effects = {}
    for name,value in zip(PARAMETERS,alternate):
        trial = run('rule',17,MATERIALS[0],{**baseline,name:value})
        changed = [i+1 for i,a in enumerate(base['checkpoints']) if i >= len(trial['checkpoints']) or a != trial['checkpoints'][i]]
        effects[name] = dict(value=value, changed=changed, error=trial['error'])
    result = dict(environment=platform.platform(), python=sys.version, baseline=baseline,
                  observations=samples, joint_results={e:information(s) for e,s in samples.items()},
                  parameter_effects=effects, scope='Python workflow through regenerated proof source and delivery; Lean, listening and synthesis excluded')
    print(json.dumps(result,ensure_ascii=False,indent=2))


if __name__ == '__main__':
    main()
