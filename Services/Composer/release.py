import hashlib
from importlib.metadata import version as dependency_version
import json
from pathlib import Path
import platform
import zipfile

if __package__:
    from . import composer as c, work_program
else:
    import composer as c
    import work_program


def _environment():
    return dict(python=platform.python_version(),
                dependencies={p:dependency_version(p) for p in ('mido','z3-solver','packaging')})


def _program_files(inputs):
    program = Path(work_program.__file__).read_text(encoding='utf-8').encode()
    materials = c.canonical(json.loads(Path(__file__).with_name('materials.json').read_bytes()))
    return {'work_program.py':program, 'inputs.json':c.canonical(inputs), 'defaults.json':materials,
            'runtime.json':c.canonical(dict(_environment(), source_sha256=hashlib.sha256(program).hexdigest()))}


def freeze(project, *, program_files=None):
    version = c.current(project)
    cert = c.certificate_bundle(project)
    files = {'project.json': c.canonical(project), 'certificate.json': c.canonical(cert),
             'score.json': c.canonical(version['score']), 'score-data.json': c.canonical(cert['score_data']),
             'certificate.lean': c.generate_lean_certificate(project).encode(),
             'explanation.json': c.canonical(c.explain(version)),
             'verification.json': c.canonical(c.verify(version['score'], version['spec'])),
             'score.musicxml': c.export_version(version,'musicxml'),
             'score.lilypond': c.export_version(version,'lilypond'), 'score.mid': c.export_version(version,'midi')}
    spec = version['spec']
    rules = {r['id']:r for r in spec['rules']}
    files['spec.json'] = c.canonical(spec)
    files['materials.json'] = c.canonical(spec.get('source_materials',[]))
    files['exchange.json'] = c.canonical(dict(
        tempo_bpm=c.tempo(version), instruments=c.instruments(version),
        native_fields=['id','source','controls','rule evidence'],
        midi=dict(ppqn=480, pitch='12-TET MIDI key', losses=['enharmonic spelling','frequency ratios']),
        notation=dict(checked=['spelled pitch','duration','voice order'], losses=['frequency ratios','velocity']),
        audio='not included', listening='not performed'))
    for rule, filename in [('cue-timing','cues'), ('transition-edges','transitions'), ('band','chords-and-lyrics'),
                           ('bhupali','tuning'), ('rhythm-cycle','cycle'), ('row-groups','series'),
                           ('movement-themes','movements'), ('doubling','orchestration')]:
        if rule in rules:
            files[filename+'.json'] = c.canonical(rules[rule])
    if 'transition-edges' in rules:
        for i,section in enumerate(rules['transition-edges']['sections']):
            a, b = c.rational(section['start']), c.rational(section['end'])
            lines = [[e for start,end,e in c._time_voice(line) if a <= start and end <= b] for line in version['score']['voices']]
            segment = dict(version=1,voices=lines)
            files[f'section-{i+1}.mid'] = c.export_score(segment,'midi',c.tempo(version),parts=c.instruments(version))
            files[f'section-{i+1}.ly'] = c.export_score(segment,'lilypond')
    for i, line in enumerate(version['score']['voices']):
        score = dict(version=1,voices=[line])
        fields = ('meter','tempo','band') if i == 0 else ('meter','tempo')
        part = dict(score=score,spec=dict(instruments=[c.instruments(version)[i]],
                                         rules=[r for r in spec['rules'] if r['id'] in fields]))
        files[f'part-{i+1}.musicxml'] = c.export_version(part,'musicxml')
        files[f'part-{i+1}.ly'] = c.export_score(score,'lilypond')
        files[f'part-{i+1}.mid'] = c.export_score(score,'midi',c.tempo(version),parts=[c.instruments(version)[i]])
    if program_files:
        files.update(program_files)
    files['manifest.json'] = c.canonical(c.package_manifest(project, files))
    return files


def package(project, target, *, inputs=None):
    files = freeze(project, program_files=_program_files(inputs) if inputs is not None else None)
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
        for name, data in files.items():
            archive.writestr(name, data)


def _read_delivery(path):
    with zipfile.ZipFile(path) as archive:
        records = archive.infolist()
        if len(records) != len(set(archive.namelist())) or sum(r.file_size for r in records) > 128*1024*1024:
            raise ValueError('duplicate or oversized delivery')
        return {r.filename: archive.read(r) for r in records}


def rerun(path):
    files = _read_delivery(path)
    c.replay_delivery(files)
    if 'inputs.json' not in files:
        raise ValueError('delivery has no program inputs')
    inputs = json.loads(files['inputs.json'])
    for name, value in _program_files(inputs).items():
        if files.get(name) != value:
            raise ValueError('local program or environment mismatch: ' + name)
    fresh = work_program.run(**inputs)
    frozen = json.loads(files['project.json'])
    if fresh['current'] != frozen['current'] or fresh['versions'] != frozen['versions']:
        raise ValueError('program rerun changed score, spec or decisions')
    return dict(status='program-rerun-passed',versions=len(fresh['versions']),
                score_sha256=c.current(fresh)['score_sha256'])


def replay(path, rebuild):
    files = _read_delivery(path)
    result = c.replay_delivery(files)
    project = json.loads(files['project.json'])
    program = None
    if 'inputs.json' in files:
        names = ('work_program.py','inputs.json','defaults.json','runtime.json')
        if not all(name in files for name in names):
            raise ValueError('incomplete frozen program')
        program = {name:files[name] for name in names}
        if hashlib.sha256(program['work_program.py']).hexdigest() != json.loads(program['runtime.json'])['source_sha256']:
            raise ValueError('program source digest mismatch')
    expected = freeze(project, program_files=program)
    if expected.keys() != files.keys():
        raise ValueError('unexpected or missing delivery outputs')
    for name, data in expected.items():
        if files[name] != data:
            raise ValueError('output reconstruction mismatch: ' + name)
    versions = project['versions']
    known = {}
    for v in versions:
        parent = v['parent']
        if v['version_id'] in known or (known and parent not in known) or (not known and parent is not None):
            raise ValueError('invalid provenance chain')
        known[v['version_id']] = c.current(project, v['version_id'])
        op = v['operation']
        if 'verification' in op and op['verification'] != c.verify(v['score'],v['spec']):
            raise ValueError('stale decision verification')
        if op['kind'] in ('compose','continue_piece') or 'selected' in op:
            candidates = [dict(item,verification=c.verify(item['score'],item['spec'])) for item in op.get('candidates',[])]
            c.validate_candidates(known[parent], candidates)
            selected = next((x for x in candidates if x['candidate_id']==op['selected']),None)
            if not selected or selected['score'] != v['score'] or selected['spec'] != v['spec']:
                raise ValueError('selected score or spec does not match frozen decision')
            if c.compare(candidates,op['selected']) != op.get('comparison'):
                raise ValueError('stale candidate comparison')
        if op['kind'] in ('arrange','orchestrate'):
            reconstructed = dict(project,versions=versions[:len(known)-1],current=parent)
            parts = 'orchestra' if op['kind'] == 'orchestrate' else v['spec']['instruments']
            if c.arrange(reconstructed,parts) != v:
                raise ValueError('stale orchestration or voice mapping')
        if 'writable' in op:
            reconstructed = dict(project,versions=versions[:len(known)-1],current=parent)
            revision = c.rewrite(reconstructed,v['score'],writable=op['writable'],spec=v['spec'],operation=op['kind'])
            if revision != v:
                raise ValueError('stale revision dependencies')
    if rebuild:
        target = Path(rebuild)
        target.mkdir(parents=True, exist_ok=True)
        (target / 'ComposerProof.lean').write_bytes(expected['certificate.lean'])
        (target / 'score-data.json').write_bytes(expected['score-data.json'])
    return dict(result, reconstructed=list(expected), versions=len(known))
