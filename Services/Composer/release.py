import json
from pathlib import Path
import zipfile

if __package__:
    from . import composer as c
else:
    import composer as c


def freeze(project):
    version = c.current(project)
    cert = c.certificate_bundle(project)
    files = {'project.json': c.canonical(project), 'certificate.json': c.canonical(cert),
             'score.json': c.canonical(version['score']), 'score-data.json': c.canonical(cert['score_data']),
             'certificate.lean': c.generate_lean_certificate(project).encode(),
             'explanation.json': c.canonical(c.explain(version)),
             'verification.json': c.canonical(c.verify(version['score'], version['spec'])),
             'score.musicxml': c.export_version(version,'musicxml'),
             'score.lilypond': c.export_version(version,'lilypond'), 'score.mid': c.export_version(version,'midi')}
    for i, line in enumerate(version['score']['voices']):
        score = dict(version=1,voices=[line])
        files[f'part-{i+1}.ly'] = c.export_score(score,'lilypond')
        files[f'part-{i+1}.mid'] = c.export_score(score,'midi',c.tempo(version),parts=[c.instruments(version)[i]])
    files['manifest.json'] = c.canonical(c.package_manifest(project, files))
    return files


def package(project, target):
    files = freeze(project)
    target = Path(target)
    target.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(target, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
        for name, data in files.items():
            archive.writestr(name, data)


def replay(path, rebuild):
    with zipfile.ZipFile(path) as archive:
        records = archive.infolist()
        if len(records) != len(set(archive.namelist())) or sum(r.file_size for r in records) > 128*1024*1024:
            raise ValueError('duplicate or oversized delivery')
        files = {r.filename: archive.read(r) for r in records}
    result = c.replay_delivery(files)
    project = json.loads(files['project.json'])
    expected = freeze(project)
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
        for candidate in op.get('candidates',[]):
            if candidate['input_sha256'] != c.digest(known[parent]):
                raise ValueError('candidate parent mismatch')
            report = c.verify(candidate['score'],candidate['spec'])
            if report['violations'] or candidate['preference_cost'] != sum(t['weighted_cost'] for t in report['preference_costs']):
                raise ValueError('invalid candidate or selection cost')
            if any(candidate[k+'_sha256'] != c.digest(candidate[k]) for k in ('score','spec')):
                raise ValueError('changed candidate payload')
            if candidate['candidate_id'] == op['selected'] and candidate['score'] != v['score']:
                raise ValueError('selected score does not match frozen decision')
    if rebuild:
        target = Path(rebuild)
        target.mkdir(parents=True, exist_ok=True)
        (target / 'ComposerProof.lean').write_bytes(expected['certificate.lean'])
        (target / 'score-data.json').write_bytes(expected['score-data.json'])
    return dict(result, reconstructed=list(expected), versions=len(known))
