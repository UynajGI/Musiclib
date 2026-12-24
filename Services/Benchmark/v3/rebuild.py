import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from ..benchmark import canonical, digest
from .acceptance import permission_issues
from .bank_plan import registration
from .dcml import COLLECTIONS, REVISIONS
from .pilot import save


BINDINGS = {
    'index.json': 'dbe8cd03c454ad51bdccaa60aaf359acba57087cee9a73e159aaf9c8d82e277c',
    'permissions': '856ed990885e1840c7890aa534b35077cf56908646230d5c653c08369da64fd4',
    'cohort': 'b9b98dd5ed1c0b8e948110f9f18cfc728cfdbc2a7957efb0abfc0dd04797c83e',
}


def checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError('changed input: '+path.name)
    return data


def write_rows(path, rows):
    checksum = hashlib.sha256()
    with path.open('xb') as out:
        for row in rows:
            line = canonical(row)+b'\n'
            out.write(line)
            checksum.update(line)
    return checksum.hexdigest()


def historical(bank, permissions, cohort):
    index = json.loads(checked(bank/'index.json', BINDINGS['index.json']))
    archive = {key: json.loads(checked(bank/(key+'.json'), sha)) for key, sha in index.items()}
    protocol = archive['protocol']
    for name in ('inventory', 'sources', 'tasks'):
        if protocol[name] != digest(archive[name]):
            raise ValueError('archive binding mismatch: '+name)
    rights = json.loads(checked(permissions, BINDINGS['permissions']))
    if rights['source_index'] != BINDINGS['index.json']:
        raise ValueError('permissions not bound to seven-bank')
    past = json.loads(checked(cohort, BINDINGS['cohort']))
    return archive, rights, past


def exposure(row, archive):
    return dict(archive=archive, id=row['id'], work=row['work'], parent=row['parent'],
                adaptations=row['adaptations'], split=row['split'], content_sha256=row['sha256'],
                eligible_new=False, reason='historical_'+row['split'])


def evidence(entry, source, scopes, license_hash):
    if source is None:
        if 'excluded' not in entry:
            raise ValueError('unaccounted work')
        return dict(status='missing', reason='no selected source', scopes=None)
    selected = next(m for m in entry['movements'] if m['path'] == entry['selected'])
    problems = list(permission_issues(dict(source, permission_evidence=scopes)))
    if not problems:
        for scope in ('training', 'evaluation'):
            row = scopes[scope]
            if (row.get('content_sha256') != source['sha256'] or row.get('score_uri') != selected['uri']
                    or row.get('license') != entry['license'] or row.get('license') != source['license']
                    or row.get('tsv_sha256', row.get('mxl_sha256')) != selected['sha256']
                    or row.get('local_readme_sha256', row.get('license_sha256')) != license_hash
                    or not row.get('policy_statement')):
                problems.append(scope)
    if problems or source['uri'] != selected['uri'] or source['sha256'] != entry['transformed']:
        raise ValueError('inconsistent permissions: '+entry['work']+' '+str(problems))
    return dict(status='historical_only', source_id=source['id'], selected=selected['path'], scopes=scopes)


def inventory(archive, rights, dcml, openscore):
    protocol = archive['protocol']
    revisions = dict(REVISIONS, **{k: r['revision'] for k, r in protocol['releases'].items()})
    licenses = dict(rights['local_readme_sha256'], **{k: protocol['license_sha256'] for k in protocol['releases']})
    roots, unmatched = {}, {}
    for key in revisions:
        root = (dcml if key in COLLECTIONS else openscore)/key
        roots[key] = root
        checked(root/('README.md' if key in COLLECTIONS else 'LICENSE.txt'), licenses[key])
        paths = (root/'notes').glob('*.tsv') if key in COLLECTIONS else (root/'scores').rglob('*.mxl')
        unmatched[key] = {p.relative_to(root).as_posix() for p in paths}
    items = {r['work']: r for r in archive['sources'] if r['split'] == 'ood'}
    if {s['id'] for s in items.values()} != set(rights['permissions']):
        raise ValueError('permission roster mismatch')
    seen, groups, permissions, exposed = set(), [], [], []
    for entry in archive['inventory']:
        work = entry['work']
        key = work.split('/')[0]
        if work in seen or digest(entry['movements']) != entry['source_digest']:
            raise ValueError('invalid work binding: '+work)
        seen.add(work)
        files = []
        for movement in entry['movements']:
            path = movement['path']
            if path is not None:
                if key in COLLECTIONS:
                    path = path.removeprefix(key+'/')
                if path not in unmatched[key]:
                    raise ValueError('unknown or repeated input: '+path)
                unmatched[key].remove(path)
                checked(roots[key]/path, movement['sha256'])
            elif not movement.get('excluded'):
                raise ValueError('unexplained missing file')
            files.append(dict(path=path, uri=movement.get('uri'), sha256=movement.get('sha256'),
                              declared=movement.get('declared'), excluded=movement.get('excluded')))
        source = items.pop(work, None)
        scopes = rights['permissions'][source['id']] if source else None
        proof = evidence(entry, source, scopes, licenses[key])
        permissions.append(dict(work=work, collection=key, license=entry['license'], license_sha256=licenses[key],
                                historical_policy=dict(training=entry['training'], evaluation=entry['evaluation'],
                                                       redistribute=False), **proof))
        groups.append(dict(work=work, collection=key, revision=revisions[key], attribution=entry['attribution'],
                           files=files, source_digest=entry['source_digest'], selected=entry.get('selected'),
                           excluded=entry.get('excluded'), eligible_new=False, reason='historical_screening'))
        if source:
            exposed.append(exposure(source, 'seven-bank'))
        else:
            exposed.append(dict(archive='seven-bank', work=work, parent=work, adaptations=[], id=None,
                                split=None, eligible_new=False, reason='historical_screening'))
    if items or any(unmatched.values()):
        raise ValueError('unaccounted historical sources or score files')
    return groups, permissions, exposed


def run(bank, permissions, cohort, dcml, openscore, output):
    archive, rights, past = historical(bank, permissions, cohort)
    groups, proofs, exposed = inventory(archive, rights, dcml, openscore)
    exposed.extend(exposure(r, 'seven-bank') for r in archive['sources'] if r['split'] == 'train')
    exposed.extend(exposure(r, 'cohort330') for r in past)
    if len({(e['archive'], e['work']) for e in exposed}) != len(exposed):
        raise ValueError('duplicate work within historical archive')
    summary = {}
    for key in sorted({g['collection'] for g in groups}):
        records = [g for g in groups if g['collection'] == key]
        files = [m for g in records for m in g['files']]
        summary[key] = dict(groups=len(records), files=sum(bool(m['path']) for m in files),
                            selected=sum(bool(g['selected']) for g in records),
                            aliases=sum(bool(m['path'] and m['declared'] and m['path'] != m['declared']) for m in files),
                            exclusions=Counter(m['excluded'] for m in files if m['excluded']))
    counts = dict(collections=summary, permissions=Counter(p['status'] for p in proofs),
                  exposures=Counter(e['reason'] for e in exposed), eligible_new=0, works=len(groups),
                  files=sum(c['files'] for c in summary.values()))
    plan = registration()
    output.mkdir(mode=0o700, exist_ok=False)
    hashes = {k+'.jsonl': write_rows(output/(k+'.jsonl'), rows)
              for k, rows in [('inventory', groups), ('permissions', proofs), ('exposure', exposed)]}
    hashes['registry.json'] = save(output/'registry.json', plan)
    hashes['summary.json'] = save(output/'summary.json', counts)
    return save(output/'index.json', dict(schema='musiclib.benchmark.p0.inventory.1', inputs=BINDINGS, files=hashes))


def main():
    parser = argparse.ArgumentParser()
    for key in ('bank', 'permissions', 'cohort', 'dcml', 'openscore', 'output'):
        parser.add_argument(key, type=Path)
    print(run(**vars(parser.parse_args())))


if __name__ == '__main__':
    main()
