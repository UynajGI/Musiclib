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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('sources', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--family', choices=FAMILIES, required=True)
    parser.add_argument('--replay')
    args = parser.parse_args()
    archived = read(args.output) if args.replay else None
    if archived is not None and digest(archived) != args.replay:
        raise ValueError('update binding mismatch')
    result = run(read(args.sources), args.family, archived)
    if archived is None:
        save(args.output, result)
    print(digest(result))


if __name__ == '__main__':
    main()
