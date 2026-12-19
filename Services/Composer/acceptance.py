import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import subprocess

from . import composer as c, parallel_proof, release


def domain_checks():
    domain = [c.build_score([[76,76],[54,key],[47,52],[36,36]]) for key in (59,60,62)]
    form = dict(id='form',segments=[dict(id=str(i),start=[i,1],end=[i+1,1]) for i in range(2)])
    for profile,weight in [('palestrina',None),('chorale',3),('chorale',[1,3])]:
        rule = c.parallel_perfect_rule(profile)
        if weight is not None:
            rule['weight'] = weight
        spec = c.empty_spec(rules=[form,dict(id='meter',value=[2,4]),rule])
        full = c.search_domain(spec,domain)
        short = c.search_domain(spec,domain,limit=1)
        first = c.search_domain(spec,domain[:1])
        if (full['best_explored'] != [1,2] or short['status'] != 'budget_exhausted' or
                first['feasible'] != (weight is not None) or first['rows'] != short['rows']):
            raise ValueError('unexpected bounded domain result')
        for row,score in zip(full['rows'],domain,strict=True):
            hits = c._parallel_perfect(score)
            value = c._parallel_weight(rule)
            if bool(row['violations']) != (value is None and bool(hits)) or c.rational(row['exact_cost']) != len(hits)*(value or 0):
                raise ValueError('enumeration disagrees with parallel rule')
            lines = ['import Services.Validation.Check','open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint',
                     'namespace ComposerProof',f'def certifiedScore : Score := {c.lean_score_literal(score)}',
                     *parallel_proof.declarations(score,hits,value),'end ComposerProof']
            yield '\n'.join(lines)+'\n',dict(profile=profile,weight=weight,row=row,best=full['best_explored'],
                                               prefix=short['status'],singleton=first['status'])


def pair_names(count):
    return [f'pair_{b}_{a}_checked' for a in range(count) for b in range(a + 1, count)]


def certificate_names(version):
    rules = {r['id']: r for r in version['spec']['rules']}
    names = ['structure_ok', 'round_trip']
    if 'quartet' in rules:
        names.append('quartet')
    if 'parallel-perfect' in rules:
        names.extend(pair_names(len(version['score']['voices'])))
    labels = []
    slots = rules.get('harmonic-layout', {}).get('slots', [])
    for i, slot in enumerate(slots):
        if not i or any(slot[k] != slots[i-1][k] for k in ('section', 'voice')):
            labels.append('layout_theme')
    if rules.get('quartet', {}).get('inversion'):
        for beat in range(32, 96, 16):
            labels.extend((f'viola_inversion_{beat}', f'violin_imitation_{beat+8}'))
    for rule, label in [('movement-themes', 'movement'), ('band', 'chorus')]:
        labels.extend(label for _ in rules.get(rule, {}).get('entries', []))
    if 'bhupali' in rules:
        labels.extend(['cycle'] * 4)
    if 'row-groups' in rules:
        row = rules['row-groups']
        labels.extend(f"serial_{op}_voice{v}_group{row['width']}" for op in row['transforms'] for v in (1, 2))
    if 'theme' in rules.get('cue-timing', {}):
        labels.extend('cue' for _ in rules['cue-timing']['cues'])
    if 'tonic' in rules.get('transition-edges', {}):
        labels.extend(['tonic'] * (2 * len(rules['transition-edges']['sections'])))
    return names + [f'material_{i}_{label}' for i, label in enumerate(labels)]


def check_declarations(source, expected):
    declarations = re.findall(r'^theorem (\w+)', source, re.MULTILINE)
    if not declarations:
        raise ValueError('no certificate declarations')
    if expected is not None and sorted(declarations) != sorted(expected):
        raise ValueError(f'declaration coverage mismatch: expected {expected}, found {declarations}')
    return declarations


def package_sources(project, files):
    from .generator_proof import replay_generator
    version = c.current(project)
    source = c.generate_lean_certificate(project)
    key = hashlib.sha256(source.encode()).hexdigest()
    if key != json.loads(files['certificate.json'])['lean_source_sha256'] or source.encode() != files['certificate.lean']:
        raise ValueError('certificate digest mismatch')
    outputs = {'proof': (source, certificate_names(version))}
    if 'partch' in version['spec']:
        from .microtonal import partch_certificate
        native = partch_certificate(version)
        source = native.pop('source')
        if files.get('partch.lean') != source.encode() or files.get('partch.json') != c.canonical(native):
            raise ValueError('Partch certificate reconstruction mismatch')
        outputs['partch_proof'] = (source, native['expected'])
    if 'generator' in version['spec']:
        parent = c.current(project, version['parent']) if version['parent'] else None
        rebuilt = replay_generator(version, parent, archived_source=files['generator.lean'])
        source = rebuilt.pop('source')
        if source.encode() != files['generator.lean'] or c.canonical(rebuilt) != files['generator.json']:
            raise ValueError('generator certificate reconstruction mismatch')
        outputs['generator_proof'] = (source, rebuilt['expected'])
    for source, expected in outputs.values():
        check_declarations(source, expected)
    return outputs


def audit(source, target, lean_root, expected=None):
    declarations = check_declarations(source, expected)
    names = ['ComposerProof.'+name for name in declarations]
    target.write_text(source+'\n'+'\n'.join('#print axioms '+name for name in names)+'\n',encoding='utf-8')
    result = subprocess.run(['lake','env','lean','--error=hasSorry',str(target.resolve())],cwd=lean_root,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    target.with_suffix('.log').write_text(result.stdout,encoding='utf-8')
    if result.returncode:
        raise ValueError(f'Lean failed for {target}: {result.stdout[:500]}')
    axioms = {}
    for name in names:
        match = re.search(r"'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",result.stdout)
        if not match:
            raise ValueError('missing axiom report: '+name)
        axioms[name] = (match[1] or '').replace(',',' ').split()
    from .generator_proof import check_axioms
    check_axioms(axioms, names)
    return axioms


def audit_source(source):
    from .generator_timeline import _PATH_WORKLOAD_V1
    if _PATH_WORKLOAD_V1 not in source:
        return source
    return re.sub(r'^(    \(pathWorkloadOK .* := by) decide \+kernel$',
                  r'\1\n  unfold pathWorkloadOK\n  simp only [List.mergeSort_eq_insertionSort (· ≤ · : Duration → Duration → Prop)]\n  decide +kernel',
                  source, flags=re.MULTILINE)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('packages',nargs='+',type=Path)
    parser.add_argument('--lean-root',type=Path,required=True)
    parser.add_argument('--jobs',type=int,default=1)
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=False)
    records, domains, sources = [], [], {}
    for source,entry in domain_checks():
        key = hashlib.sha256(source.encode()).hexdigest()
        domains.append(dict(entry,sha256=key))
        sources[key] = (source, pair_names(4))
    for path in args.packages:
        files = release._read_delivery(path)
        result = release.replay(path, None)
        project = json.loads(files['project.json'])
        record = dict(package=str(path), sha256=hashlib.sha256(path.read_bytes()).hexdigest(), status=result['status'])
        for label, (source, names) in package_sources(project, files).items():
            key = hashlib.sha256(source.encode()).hexdigest()
            record[label] = key
            sources[key] = (source, names)
        records.append(record)
    revisions = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        checks = {}
        for key, (source, names) in sources.items():
            checked = audit_source(source)
            if checked != source:
                (args.output / (key + '.original.lean')).write_bytes(source.encode())
                revisions[key] = dict(checked_sha256=hashlib.sha256(checked.encode()).hexdigest(),
                                      lemma='List.mergeSort_eq_insertionSort')
            checks[key] = pool.submit(audit, checked, args.output / (key + '.lean'), args.lean_root, names)
        proofs = {k:task.result() for k,task in checks.items()}
    summary = dict(packages=len(records),domain_cases=len(domains),sources=len(proofs),
                   declarations=sum(map(len,proofs.values())))
    report = dict(summary=summary,packages=records,domain=domains,axioms=proofs,proof_revisions=revisions)
    (args.output/'audit.json').write_bytes(c.canonical(report))
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
