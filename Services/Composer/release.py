import hashlib
from importlib.metadata import PackageNotFoundError, version as dependency_version
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from typing import TYPE_CHECKING
import zipfile

if TYPE_CHECKING or __package__:
    from . import composer as c, work_program
else:
    import composer as c
    import work_program


def _environment():
    dependencies: dict[str, str | None] = {}
    for package in ('mido', 'z3-solver', 'packaging'):
        try:
            dependencies[package] = dependency_version(package)
        except PackageNotFoundError:
            dependencies[package] = None
    return dict(python=platform.python_version(), dependencies=dependencies)


LEGACY_SOURCES = ('__init__.py', 'work_program.py', 'composer.py', 'repertoire.py', 'quartet.py',
                  'parallel_proof.py', 'layout.py')
GENERATOR_V1_SOURCES = LEGACY_SOURCES + ('generator.py', 'generator_plan.py', 'generator_check.py', 'generator_proof.py')
GENERATOR_V2_SOURCES = GENERATOR_V1_SOURCES + ('generator_rules.py',)
GENERATOR_V3_SOURCES = GENERATOR_V2_SOURCES + ('generator_harmony.py','generator_structure.py')
GENERATOR_V4_SOURCES = GENERATOR_V3_SOURCES + ('generator_timeline.py',)
GENERATOR_V5_SOURCES = GENERATOR_V4_SOURCES + ('ensemble.py',)
GENERATOR_V6_SOURCES = GENERATOR_V5_SOURCES + ('benchmark.py',)
GENERATOR_V7_SOURCES = GENERATOR_V6_SOURCES + ('comparison.py',)
GENERATOR_V8_SOURCES = GENERATOR_V7_SOURCES + ('weighted_accompaniment.py', 'voicing.py', 'spelling.py',
                                               'rhythm_optimization.py', 'melody_harmony.py', 'microtonal.py', 'lsystem.py')
GENERATOR_V9_SOURCES = GENERATOR_V8_SOURCES + ('canon.py',)
GENERATOR_V10_SOURCES = GENERATOR_V9_SOURCES + ('budget_search.py', 'string_fingering.py')
GENERATOR_V11_SOURCES = GENERATOR_V10_SOURCES + ('enclosure.py',)
GENERATOR_V12_SOURCES = GENERATOR_V11_SOURCES + ('native_audio.py',)
GENERATOR_V13_SOURCES = GENERATOR_V12_SOURCES + ('performance_midi.py',)
IO_SOURCES = ('Services/IO/musicxml.py', 'Services/IO/lilypond.py', 'Services/IO/midi.py')
GENERATOR_V14_SOURCES = GENERATOR_V13_SOURCES + ('section_search.py',) + IO_SOURCES
PROGRAM_SOURCES = GENERATOR_V14_SOURCES + ('exchange_evidence.py',)


def _program_files(inputs, program):
    root = Path(__file__).parent
    sources = {name: ((root.parents[1] if name in IO_SOURCES else root) / name).read_text(encoding='utf-8').encode()
               for name in PROGRAM_SOURCES}
    if program is not None:
        sources['caller.py'] = Path(program).read_text(encoding='utf-8').encode()
    materials = c.canonical(json.loads((root / 'materials.json').read_bytes()))
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in sources.items()}
    runtime = dict(_environment(), source_manifest_version=15, source_sha256=hashes)
    return {**sources, 'inputs.json': c.canonical(inputs), 'defaults.json': materials,
            'runtime.json': c.canonical(runtime)}


# 002f15f through f046e3a^ used the same performance_midi.py without a format tag.
_PEDAL_ONLY_SHA256 = '60c727eabeb98f27cdc3c77c493d11e79b6eb29c3a9e3f073695da1517d7abc6'


def _performance_files(version, program_files, *, archived_midi):
    from Services.Composer.performance_midi import _performance_midi, performance_midi
    payload, report = performance_midi(version)
    if archived_midi is None:
        return payload, c.canonical(report)
    if 'techniques' in report:
        legacy = archived_midi[1] == c.canonical({k: v for k, v in report.items() if k != 'techniques'})
        if program_files is not None:
            source = program_files.get('performance_midi.py', b'')
            if legacy != (hashlib.sha256(source).hexdigest() == _PEDAL_ONLY_SHA256):
                raise ValueError('output reconstruction mismatch: performance.json')
        if legacy:
            payload, report = _performance_midi(version, map_techniques=False, follow_path=False)
    expected = payload, c.canonical(report)
    if archived_midi != expected:
        name = 'performance.mid' if archived_midi[0] != payload else 'performance.json'
        raise ValueError('output reconstruction mismatch: ' + name)
    return expected


def freeze(project: dict, *, program_files: dict[str, bytes] | None = None) -> dict[str, bytes]:
    return _freeze(project, program_files, None, archived_midi=None)


def _freeze(project: dict, program_files: dict[str, bytes] | None, archived_source: bytes | None, *,
            archived_midi: tuple[bytes | None, bytes | None] | None) -> dict[str, bytes]:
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
    if 'generator' in spec:
        from Services.Composer.generator_proof import replay_generator
        known: dict[str, dict] = {}
        for row in project['versions']:
            checked = c.current(project, row['version_id'])
            selected = row['version_id'] == version['version_id']
            proof = replay_generator(checked, known.get(row['parent']),
                                     archived_source=archived_source if selected else None)
            known[row['version_id']] = checked
            if selected:
                files['generator.lean'] = proof.pop('source').encode()
                files['generator.json'] = c.canonical(proof)
    rules = {r['id']:r for r in spec['rules']}
    files['spec.json'] = c.canonical(spec)
    files['materials.json'] = c.canonical(spec.get('source_materials',[]))
    files['exchange.json'] = c.canonical(dict(
        tempo_bpm=c.tempo(version), instruments=c.instruments(version),
        native_fields=['id','source','controls','rule evidence'],
        midi=dict(ppqn=480, pitch='12-TET MIDI key', losses=['enharmonic spelling','frequency ratios']),
        notation=dict(checked=['spelled pitch','duration','voice order'], losses=['frequency ratios','velocity']),
        audio='not included', listening='not performed'))
    plan = spec.get('generator',{}).get('plan',{})
    if plan.get('performance', {}).get('sustain'):
        files['performance.mid'], files['performance.json'] = _performance_files(
            version, program_files, archived_midi=archived_midi)
    if 'partch' in spec:
        from Services.Composer.microtonal import partch_certificate
        native_proof = partch_certificate(version)
        files['partch.lean'] = native_proof.pop('source').encode()
        files['partch.json'] = c.canonical(native_proof)
        files['tuning.json'] = c.canonical(spec['partch'])
    if 'partch' in spec or any(field in plan for field in ('ensemble', 'meters', 'part_meters', 'performance')):
        files['projection.json'] = c.canonical({fmt:c.exchange(version,fmt)[1] for fmt in ('musicxml','lilypond','midi')})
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
        part: dict = dict(score=score,spec=dict(instruments=[c.instruments(version)[i]],
                                         rules=[r for r in spec['rules'] if r['id'] in fields]))
        if 'part_meters' in plan:
            part['spec']['generator'] = dict(plan={**plan, 'names': [plan['names'][i]]})
        elif 'meters' in plan:
            part['spec']['generator'] = dict(plan=plan)
        files[f'part-{i+1}.musicxml'] = c.export_version(part,'musicxml')
        files[f'part-{i+1}.ly'] = c.export_score(score,'lilypond')
        files[f'part-{i+1}.mid'] = c.export_score(score,'midi',c.tempo(version),parts=[c.instruments(version)[i]])
    if program_files:
        files.update(program_files)
    files['manifest.json'] = c.canonical(c.package_manifest(project, files))
    return files


def package(project: dict, target: str | Path, *, inputs: dict | None = None, program: str | Path | None = None) -> None:
    if program is not None and inputs is None:
        raise ValueError('caller program requires inputs')
    files = freeze(project, program_files=_program_files(inputs, program) if inputs is not None else None)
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


def rerun(path: str | Path, *, trusted_program: str | Path | None = None) -> dict:
    files = _read_delivery(path)
    c.replay_delivery(files)
    if 'inputs.json' not in files:
        raise ValueError('delivery has no program inputs')
    if ('caller.py' in files) != (trusted_program is not None):
        raise ValueError('only caller deliveries require a trusted local program')
    inputs = json.loads(files['inputs.json'])
    local_files = _program_files(inputs, trusted_program)
    for name, value in local_files.items():
        if files.get(name) != value:
            raise ValueError('local program or environment mismatch: ' + name)
    source_root = Path(work_program.__file__).parent
    with tempfile.TemporaryDirectory() as temporary:
        temp_root = Path(temporary)
        inputs_path, output_path = temp_root / 'inputs.json', temp_root / 'project.json'
        inputs_path.write_bytes(files['inputs.json'])
        command = [sys.executable, '-I', '-B', str(source_root / 'work_program.py'), str(inputs_path), str(output_path)]
        if trusted_program is not None:
            command.extend(['--trusted-program', str(Path(trusted_program).resolve(strict=True))])
        result = subprocess.run(command, cwd=temp_root, capture_output=True, text=True)
        if result.returncode:
            raise ValueError('program rerun failed: ' + result.stderr.strip())
        fresh = json.loads(output_path.read_text(encoding='utf-8'))
    frozen = json.loads(files['project.json'])
    if fresh['current'] != frozen['current'] or fresh['versions'] != frozen['versions']:
        raise ValueError('program rerun changed score, spec or decisions')
    return dict(status='program-rerun-passed',versions=len(fresh['versions']),
                score_sha256=c.current(fresh)['score_sha256'])


def replay(path: str | Path, rebuild: str | Path | None) -> dict:
    files = _read_delivery(path)
    result = c.replay_delivery(files)
    project = json.loads(files['project.json'])
    program = None
    if 'inputs.json' in files:
        fixed_names = ('inputs.json','defaults.json','runtime.json')
        if not all(name in files for name in fixed_names):
            raise ValueError('incomplete frozen program')
        runtime = json.loads(files['runtime.json'])
        source_hashes = runtime.get('source_sha256')
        if 'source_manifest_version' in runtime:
            version = runtime['source_manifest_version']
            if type(version) is not int or version not in (14, 15):
                raise ValueError('unsupported frozen source manifest version')
            expected_sources = GENERATOR_V14_SOURCES if version == 14 else PROGRAM_SOURCES
            if not isinstance(source_hashes, dict) or set(source_hashes) - {'caller.py'} != set(expected_sources):
                raise ValueError('incomplete frozen source manifest')
        elif isinstance(source_hashes, str):
            source_hashes = {'work_program.py':source_hashes}
        elif not isinstance(source_hashes, dict) or set(source_hashes) - {'caller.py'} not in (
                set(LEGACY_SOURCES), set(GENERATOR_V1_SOURCES), set(GENERATOR_V2_SOURCES),
                set(GENERATOR_V3_SOURCES), set(GENERATOR_V4_SOURCES), set(GENERATOR_V5_SOURCES),
                set(GENERATOR_V6_SOURCES), set(GENERATOR_V7_SOURCES), set(GENERATOR_V8_SOURCES),
                set(GENERATOR_V9_SOURCES), set(GENERATOR_V10_SOURCES), set(GENERATOR_V11_SOURCES),
                set(GENERATOR_V12_SOURCES), set(GENERATOR_V13_SOURCES), set(PROGRAM_SOURCES)):
            raise ValueError('incomplete frozen source manifest')
        source_names = tuple(sorted(source_hashes))
        names = (*source_names, *fixed_names)
        if not all(name in files for name in names):
            raise ValueError('incomplete frozen program')
        program = {name:files[name] for name in names}
        for name, expected_hash in source_hashes.items():
            if hashlib.sha256(program[name]).hexdigest() != expected_hash:
                raise ValueError('program source digest mismatch: ' + name)
    expected = _freeze(project, program, files.get('generator.lean'),
                       archived_midi=(files.get('performance.mid'), files.get('performance.json')))
    if expected.keys() != files.keys():
        raise ValueError('unexpected or missing delivery outputs')
    for name, data in expected.items():
        if files[name] != data:
            raise ValueError('output reconstruction mismatch: ' + name)
    versions = project['versions']
    known: dict[str, dict] = {}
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
