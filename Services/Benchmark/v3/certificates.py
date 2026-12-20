import argparse
from pathlib import Path

from Services.Composer.composer import digest as score_digest
from Services.Composer.generator_plan import Plan
from Services.Composer.generator_proof import audit_generator, check_axioms, generator_certificate
from ..benchmark import digest
from .pilot import replay, save


def collect(tasks, runs):
    unique, links = {}, []
    for family, model in runs.items():
        for phase, rows in model['phases'].items():
            for row in rows:
                task = tasks[row['id']]
                score = row['raw']['score']
                plan = Plan.restore(task['input']['plan'])
                certificate = generator_certificate(plan, score, task['harmony'])
                key = digest(certificate)
                if (key != row['audit']['certificate'] or certificate['score_sha256'] != score_digest(score)
                        or certificate['plan_sha256'] != score_digest(plan.data)
                        or certificate['source_sha256'] != row['audit']['audit']['source_sha256']):
                    raise ValueError('score or source binding mismatch')
                unique.setdefault(key, (plan, score, task['harmony']))
                links.append(dict(family=family, phase=phase, task=row['id'], certificate=key,
                                  program=certificate['program'], task_success=row['success']))
    return unique, links


def export(tasks, runs, output, lean_root):
    unique, links = collect(tasks, runs)
    output.mkdir(parents=True, mode=0o700, exist_ok=False)
    entries = {}
    for index, (key, (plan, score, harmony)) in enumerate(sorted(unique.items())):
        target = output/f'BenchmarkV3_{index}.lean'
        certificate = generator_certificate(plan, score, harmony)
        names = ['ComposerProof.'+name for name in certificate['expected']]
        if lean_root is None:
            target.write_text(certificate['source'], encoding='utf-8')
            status, axioms = 'pending_external_kernel_audit', None
        else:
            audit = audit_generator(plan, score, harmony, target, lean_root)
            status, axioms = audit['status'], audit['axioms']
            if status != 'kernel_and_axioms_checked' or any(audit[k] != value for k,value in certificate.items() if k != 'status'):
                raise ValueError('kernel evidence does not match the collected certificate')
            check_axioms(axioms, names)
        expected = certificate['source']
        if lean_root is not None:
            expected += '\n'+'\n'.join('#print axioms '+name for name in axioms)+'\n'
        if target.read_text(encoding='utf-8') != expected:
            raise ValueError('archived source mismatch')
        entries[key] = dict(file=target.name, source=certificate['source_sha256'], score=certificate['score_sha256'],
                            plan=certificate['plan_sha256'], scope=certificate['scope'], names=names,
                            status=status, axioms=axioms)
    return dict(entries=entries, outputs=links, audited=sum(r['axioms'] is not None for r in entries.values()),
                declarations=sum(len(r['names']) for r in entries.values()))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('binding')
    parser.add_argument('output', type=Path)
    parser.add_argument('--lean-root', type=Path)
    args = parser.parse_args()
    _, tasks, runs, _ = replay(args.root, args.binding)
    result = export(tasks, runs, args.output.resolve(), args.lean_root.resolve() if args.lean_root else None)
    print(save(args.output/'certificates.json', dict(result, binding=args.binding)))


if __name__ == '__main__':
    main()
