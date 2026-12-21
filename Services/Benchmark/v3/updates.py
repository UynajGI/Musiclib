import argparse
from pathlib import Path

from ..benchmark import digest
from .bank import item, source_graph
from .human import proportion
from .learners import FAMILIES, train
from .pilot import evaluate, read, save
from .statistics import crossed


def run(records, family, archived):
    if any(r['split'] not in ('train','dev') or 'specification' in r for r in records):
        raise ValueError('only training and development melody sources are accepted')
    source_graph(records)
    training = [r for r in records if r['split']=='train']
    dev = [r for r in records if r['split']=='dev']
    if not training or not dev:
        raise ValueError('missing training or development sources')
    phases = {}
    def execute(weights, sources, phase):
        saved = archived['phases'][phase] if archived is not None else None
        phases[phase] = evaluate(weights, [item(s) for s in sources], phase, saved)
        return phases[phase]
    initial = train(family, training)
    feedback = execute(initial, training, 'feedback')
    repairs = [r for r,answer in zip(training,feedback,strict=True) if not answer['success']]
    updated = train(family, training+repairs)
    before = execute(initial, dev, 'initial')
    after = execute(updated, dev, 'updated')
    delta = [b['success']-a['success'] for a,b in zip(before,after,strict=True)]
    correct = sum(r['success'] for r in before)
    metrics = dict(before_weights=digest(initial), after_weights=digest(updated), repairs=[r['id'] for r in repairs],
                   selected='updated' if sum(delta)>0 else 'initial', gained=delta.count(1), lost=delta.count(-1),
                   unchanged=delta.count(0), repaired=proportion(delta.count(1),len(dev)-correct),
                   introduced=proportion(delta.count(-1),correct),
                   difference=crossed(delta,[family]*len(dev),[r['work'] for r in dev],5000,214),
                   regressions=[dict(id=r['id'], diagnostics=r['audit']['diagnostics'], failure=r['failure'])
                                for r,d in zip(after,delta,strict=True) if d<0])
    result = dict(schema='musiclib.benchmark.v3.update', family=family, sources=digest(records),
                  initial=initial, updated=updated, phases=phases, metrics=metrics)
    if archived is not None and digest(result) != digest(archived):
        raise ValueError('training update mismatch')
    return result


def confirm(records, target, development, archived):
    if (not target or any(r['split'] != 'target' or 'specification' in r for r in target)
            or development.get('schema') != 'musiclib.benchmark.v3.update'):
        raise ValueError('frozen target and development archive required')
    source_graph([*records, *target])
    family = development['family']
    replayed = run(records, family, development)
    selected = replayed['metrics']['selected']
    phases = {}
    tasks = [item(r) for r in target]
    for label, phase in (('initial', 'target_before'), ('updated', 'target_after')):
        saved = archived['phases'][phase] if archived is not None else None
        phases[phase] = evaluate(replayed[label], tasks, phase, saved)
    before, after = phases.values()
    delta = [b['success']-a['success'] for a,b in zip(before, after, strict=True)]
    correct = sum(r['success'] for r in before)
    metrics = dict(before=proportion(correct, len(target)),
                   after=proportion(sum(r['success'] for r in after), len(target)),
                   gained=delta.count(1), lost=delta.count(-1), unchanged=delta.count(0),
                   repaired=proportion(delta.count(1), len(target)-correct),
                   introduced=proportion(delta.count(-1), correct),
                   difference=crossed(delta, [family]*len(target), [r['work'] for r in target], 5000, 214),
                   regressions=[dict(id=r['id'], diagnostics=r['audit']['diagnostics'], failure=r['failure'])
                                for r,d in zip(after,delta,strict=True) if d<0])
    result = dict(schema='musiclib.benchmark.v3.update.confirmation', family=family,
                  development=development, target=digest(target), selection=selected,
                  selected_weights=digest(replayed[selected]), phases=phases, metrics=metrics)
    if archived is not None and digest(result) != digest(archived):
        raise ValueError('target update confirmation mismatch')
    return result


def confirmation_registration(records, target, development):
    inputs = [r for r in records if r['split'] in ('train','dev')]
    if (not isinstance(target, list) or not target
            or any(r['split'] != 'target' or 'specification' in r for r in target)
            or development.get('schema') != 'musiclib.benchmark.v3.update'
            or development.get('sources') != digest(inputs)):
        raise ValueError('independent target and development archive required')
    source_graph([*records, *target])
    return dict(family=development['family'], bank=digest(records), development=digest(development),
                target=digest(target), count=len(target))


def independent(records, target, development, archived):
    registration = confirmation_registration(records, target, development)
    inputs = [r for r in records if r['split'] in ('train','dev')]
    saved = archived['confirmation'] if archived is not None else None
    verified = confirm(inputs, target, development, saved)
    result = dict(schema='musiclib.benchmark.v3.update.independent', family=development['family'],
                  registration=registration, target_records=target, confirmation=verified)
    if archived is not None and digest(result) != digest(archived):
        raise ValueError('independent update archive mismatch')
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('sources', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--family', choices=FAMILIES, required=True)
    parser.add_argument('--target', type=Path)
    parser.add_argument('--development', type=Path)
    parser.add_argument('--bank', type=Path)
    parser.add_argument('--replay')
    args = parser.parse_args()
    if bool(args.target) != bool(args.development):
        parser.error('--target and --development are required together')
    if args.bank and not args.target:
        parser.error('--bank requires --target and --development')
    archived = read(args.output) if args.replay else None
    if archived is not None and digest(archived) != args.replay:
        raise ValueError('update binding mismatch')
    records = read(args.sources)
    if args.target:
        development = read(args.development)
        if development['family'] != args.family:
            parser.error('development family mismatch')
        if args.bank:
            bank = read(args.bank)
            if digest([r for r in bank if r['split'] in ('train','dev')]) != digest(records):
                parser.error('training and development sources differ from bank')
            result = independent(bank, read(args.target), development, archived)
        else:
            result = confirm(records, read(args.target), development, archived)
    else:
        result = run(records, args.family, archived)
    if archived is None:
        save(args.output, result)
    print(digest(result))


if __name__ == '__main__':
    main()
