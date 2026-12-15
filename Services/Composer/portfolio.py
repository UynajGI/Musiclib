import argparse
from copy import deepcopy
from importlib.metadata import version
import json
from pathlib import Path
import platform
import time
import tracemalloc

if __package__:
    from . import composer as c, release, render, listening
else:
    import composer as c
    import release
    import render
    import listening


CASES = {
    'quartet-32': ('inversion-imitation',0,95,'invalid_section_connection'),
    'long-form': ('middle-orchestration',0,128,'movement_theme_mismatch'),
    'song': ('bridge-texture',3,16,'drum_mismatch'),
    'mode': ('ornament',0,0,'invalid_route'),
    'serial': ('regroup',0,0,'row_mismatch'),
    'film': ('move-cue',0,0,'cue_material_mismatch'),
    'game': ('redirect',0,63,'invalid_transition_edge')}


def replacement(family, defaults):
    if family == 'quartet-32':
        return dict(version=1,voices=[[dict(id=f'input-{i}',pitch=c._pitch_from_midi(k),duration=[1,1])
                                      for i,k in enumerate(defaults['alternate'])]])
    if family == 'song':
        return dict(chords=[0,7,5,3,2,4,7,0])
    if family == 'mode':
        return dict(route=defaults['route2'])
    if family == 'serial':
        return dict(row=defaults['row2'])
    return dict(theme=defaults['alternate'])


def deliver(project, path, *, inputs=None):
    path.mkdir(parents=True,exist_ok=True)
    c.write_project(project,path/'project.json')
    restored = c.read_project(path/'project.json')
    if restored != project:
        raise ValueError('project round trip mismatch')
    release.package(restored,path/'delivery.zip',inputs=inputs)
    if inputs is not None:
        rerun = release.rerun(path/'delivery.zip')
        (path/'rerun.json').write_bytes(c.canonical(rerun))
    replay = release.replay(path/'delivery.zip',path)
    (path/'replay.json').write_bytes(c.canonical(replay))
    return c.current(restored)['score_sha256']


def exercise(family, material, folder, options):
    control, vi, index, failure = CASES[family]
    started = time.perf_counter()
    project = c.generate(family, material=material, **options)
    initial = c.current(project)
    candidates = initial['operation']['candidates']
    generated = time.perf_counter()-started
    inputs = dict(family=family,material=material,options=options,control=control)
    hashes = dict(initial=deliver(project,folder/'initial',inputs=dict(inputs,stage='initial')))
    if family == 'long-form':
        parts = deepcopy(initial['spec']['instruments'])
        parts[0]['range'] = [30,40]
        try:
            c.arrange(project,parts)
        except ValueError as error:
            if 'instrument_range_violation' not in str(error) or 'movement-themes' not in str(error):
                raise
            (folder/'range-conflict.json').write_bytes(c.canonical(dict(parts=parts,diagnostic=str(error))))
        else:
            raise ValueError('accepted impossible theme range')
        if c.current(project) != initial:
            raise ValueError('failed arrangement changed the parent')
        c.arrange(project,'orchestra')
        hashes['orchestra'] = deliver(project,folder/'orchestra',inputs=dict(inputs,stage='orchestra'))
    parent = deepcopy(c.current(project))
    old = c.certificate_bundle(project)
    started = time.perf_counter()
    revised = c.rewrite_middle(project) if family == 'quartet-32' else c.revise(project,control)
    revision_time = time.perf_counter()-started
    if parent != c.current(project,revised['parent']) or not revised['operation']['changed_event_ids']:
        raise ValueError('revision missing or parent changed')
    try:
        c.replay_bundle(old,project)
    except ValueError as error:
        if 'stale' not in str(error):
            raise
    else:
        raise ValueError('accepted stale evidence')
    started = time.perf_counter()
    report = c.verify(revised['score'],revised['spec'])
    verification_time = time.perf_counter()-started
    if report['status'] != 'passed' or report != revised['operation']['verification']:
        raise ValueError('incremental verification differs from full verification')
    hashes['revised'] = deliver(project,folder/'revised',inputs=dict(inputs,stage='revised'))
    damaged = deepcopy(revised['score'])
    event = damaged['voices'][vi][index]
    if family == 'quartet-32':
        event['tie'] = True
    else:
        event['pitch']['alter'] += 1
    full = c.verify(damaged,revised['spec'])
    local = c.verify_incremental(parent,damaged,revised['spec'])
    if full != local['report'] or failure not in {v['kind'] for v in full['violations']}:
        raise ValueError(f'missed counterexample for {failure}')
    negative = dict(voice=vi,index=index,event=event,violations=full['violations'])
    if family in ('film','game','song'):
        spec = deepcopy(revised['spec'])
        rules = {r['id']:r for r in spec['rules']}
        if family == 'film':
            cue = rules['cue-timing']['cues'][1]
            cue['frame'] += cue['tolerance_frames'] + 1
            expected = 'cue_timing_out_of_tolerance'
        elif family == 'game':
            rules['transition-edges']['edges'][-1]['gap'] = [1,2]
            expected = 'invalid_transition_edge'
        else:
            drum = revised['score']['voices'][vi][index]
            for label,value in [('hit',drum['pitch']),('rest',None)]:
                spec['controls']['hard'].append(dict(id=label,kind='event_pitch',target=dict(event_id=drum['id']),
                                                    value=value,source=dict(kind=label)))
            expected = 'hard_constraint_conflict'
        check = c.verify(revised['score'],spec)
        if check != c.verify_incremental(parent,revised['score'],spec)['report']:
            raise ValueError('constraint counterexample differs in incremental verification')
        issue = next((e for e in check['violations'] if e['kind']==expected),None)
        if not issue:
            raise ValueError(f'missed constraint counterexample for {expected}')
        if family == 'song' and (issue['voice']!=vi or issue['beat']!=str(index) or
                                 [s['kind'] for s in issue['sources']]!=['hit','rest']):
            raise ValueError('incomplete drum conflict diagnosis')
        negative.update(constraint=issue,changed_spec=spec)
    (folder/'negative.json').write_bytes(c.canonical(negative))
    return dict(score_sha256=hashes, options=options, candidate_count=len(candidates),
                budget_exhaustions=sum('search_stop' in item['decisions'] for item in candidates),
                events=sum(map(len,revised['score']['voices'])), generation_seconds=generated,
                revision_seconds=revision_time, full_verification_seconds=verification_time,
                incremental=revised['operation']['incremental'], counterexample=failure)


def render_pair(folder, args):
    before = folder/('orchestra' if (folder/'orchestra').is_dir() else 'initial')
    after = folder/'revised'
    outputs = {}
    for path in dict.fromkeys((folder/'initial',before,after)):
        project = c.read_project(path/'project.json')
        report = render.render(project,path/'audio',args.soundfont)
        outputs[path.name] = report['full_score']['sha256']
    result = dict(mixes=outputs,listening='unreviewed')
    if args.listeners is not None:
        registration = listening.register(project,before/'audio',after/'audio',folder/'listening',
                                          args.listeners,args.required,args.conditions)
        result['protocol_sha256'] = registration['protocol']
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--backend',choices=['rule','constraint','probability'],default='rule')
    parser.add_argument('--seed',type=int,default=17)
    parser.add_argument('--soundfont',type=Path)
    parser.add_argument('--listeners',type=int)
    parser.add_argument('--required',type=int)
    parser.add_argument('--conditions')
    args = parser.parse_args()
    if any(x is not None for x in (args.listeners,args.required,args.conditions)):
        if not (args.soundfont and args.conditions and args.listeners and args.required and 1<=args.required<=args.listeners):
            parser.error('provide --soundfont, --conditions, --listeners and --required for listening')
    args.output.mkdir(parents=True,exist_ok=False)
    options = dict(backend_name=args.backend,seed=args.seed,count=2,width=4,timeout_ms=2000)
    defaults = json.loads(Path(__file__).with_name('materials.json').read_text(encoding='utf-8'))
    rows = []
    summary = dict(python=platform.python_version(),platform=platform.platform(),
                   packages={name:version(name) for name in ('mido','z3-solver')},
                   excluded=['Lean execution','human listening','external chat'],cases=rows)
    if not args.soundfont:
        summary['excluded'].append('synthesis')
    for family in CASES:
        for label,material in [('base',None),('replacement',replacement(family,defaults))]:
            tracemalloc.start()
            try:
                result = exercise(family,material,args.output/family/label,options)
                if label == 'replacement' and result['score_sha256']['initial'] == rows[-1].get('score_sha256',{}).get('initial'):
                    raise ValueError('material replacement did not change the generated score')
                result['status'] = 'passed'
            except Exception as error:
                result = dict(status='failed',error=f'{type(error).__name__}: {error}')
            finally:
                _, peak = tracemalloc.get_traced_memory()
                tracemalloc.stop()
            if args.soundfont and result['status']=='passed':
                try:
                    result.update(render_pair(args.output/family/label,args))
                except Exception as error:
                    result.update(status='failed',error=f'{type(error).__name__}: {error}')
            rows.append(dict(family=family,material=label,peak_python_bytes=peak,**result))
            (args.output/'summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2),encoding='utf-8')
            print(family,label,result['status'],result.get('error',''),flush=True)
    return int(any(r['status'] != 'passed' for r in rows))


if __name__ == '__main__':
    raise SystemExit(main())
