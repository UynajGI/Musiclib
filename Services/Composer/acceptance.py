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


def audit(source, target, lean_root):
    declarations = re.findall(r'^theorem (\w+)',source,re.MULTILINE)
    if not declarations:
        raise ValueError('no certificate declarations')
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
        used = (match[1] or '').replace(',',' ').split()
        if set(used)-{'propext','Classical.choice','Quot.sound'}:
            raise ValueError(f'unexpected axioms in {name}: {used}')
        axioms[name] = used
    return axioms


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
        sources[key] = source
    for path in args.packages:
        files = release._read_delivery(path)
        result = release.replay(path,None)
        project = json.loads(files['project.json'])
        source = c.generate_lean_certificate(project)
        key = hashlib.sha256(source.encode()).hexdigest()
        if key != json.loads(files['certificate.json'])['lean_source_sha256']:
            raise ValueError(f'certificate digest mismatch: {path}')
        records.append(dict(package=str(path),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            proof=key,status=result['status']))
        sources[key] = source
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        checks = {k:pool.submit(audit,v,args.output/(k+'.lean'),args.lean_root) for k,v in sources.items()}
        proofs = {k:task.result() for k,task in checks.items()}
    summary = dict(packages=len(records),domain_cases=len(domains),sources=len(proofs),
                   declarations=sum(map(len,proofs.values())))
    report = dict(summary=summary,packages=records,domain=domains,axioms=proofs)
    (args.output/'audit.json').write_bytes(c.canonical(report))
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
