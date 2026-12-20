import json
import sys
import time
from collections import Counter, defaultdict

import numpy as np

from Services.Composer.composer import build_score
from ..benchmark import digest
from .bank import key
from .models import EXTRA, train_extra, votes_extra

FAMILIES = ('markov', 'ridge', 'neighbors')


SEVEN = FAMILIES + EXTRA


def context(history, index, durations, center):
    last = history[-1] if history else center
    delta = last-history[-2] if len(history) >= 2 else 0
    numerator, denominator = durations[index]
    return [last-center, delta, index, numerator if denominator == 1 else numerator/denominator]


def features(x):
    x = np.asarray(x, float)
    return np.concatenate([np.ones((len(x), 1)), x, x**2,
                           *(x[:, j:j+1] == np.arange(-8, 9) for j in range(4))], axis=1)


def train(family, examples):
    if family not in SEVEN or not examples:
        raise ValueError('unknown family or empty training set')
    x, y = [], []
    for source in examples:
        if source.get("split") != "train" or source.get("training") is not True:
            raise ValueError('unauthorized feedback')
        if digest(source["score"]) != source["sha256"]:
            raise ValueError("training score changed")
        voice = source['score']['voices'][0]
        notes = [key(e) for e in voice]
        durations = [e['duration'] for e in voice]
        center = (min(notes)+max(notes))//2
        for i, note in enumerate(notes):
            x.append(context(notes[:i], i, durations, center))
            y.append(note - (notes[i-1] if i else center))
    if family == 'markov':
        table = defaultdict(Counter)
        for row, target in zip(x, y):
            table[str(row[0])][str(target)] += 1
        return dict(family=family, transitions=dict(table), fallback=dict(Counter(map(str, y))))
    if family == 'neighbors':
        return dict(family=family, contexts=x, intervals=y, k=7)
    if family in EXTRA:
        return train_extra(family, x, y)
    design = features(x)
    labels, inverse = np.unique(y, return_inverse=True)
    weights = np.linalg.solve(design.T @ design+np.eye(design.shape[1]), design.T @ np.eye(len(labels))[inverse])
    return dict(family=family, labels=labels.tolist(), weights=weights.round(10).tolist())


def predict(model, row, rng):
    if model['family'] == 'markov':
        counts = model['transitions'].get(str(row[0]), model['fallback'])
        votes = {int(k):v for k,v in counts.items()}
    elif model['family'] == 'neighbors':
        distance = np.sum(((np.asarray(model['contexts'])-row)*[2, 1, 1, 1])**2, axis=1)
        nearest = np.argsort(distance, kind='stable')[:model['k']]
        votes = Counter(model['intervals'][j] for j in nearest)
    elif model["family"] in EXTRA:
        votes = votes_extra(model, row)
    else:
        scores = (features([row]) @ np.asarray(model["weights"]))[0]
        if rng is None:
            return model['labels'][int(np.argmax(scores))]
        votes = dict(zip(model['labels'], np.exp(scores-scores.max()), strict=True))
    if rng is None:
        return min(votes, key=lambda k: (-votes[k], abs(k), k))
    labels = sorted(votes)
    weights = np.asarray([votes[k] for k in labels], float)
    return int(rng.choice(labels, p=weights/weights.sum()))


def generate(model, request):
    rng = np.random.default_rng(request['sample_seed']) if 'sample_seed' in request else None
    data = request['input']
    durations = data['durations']
    parent = data['score']
    locked = set(request['locked_event_ids'])
    fixed = {e['id']: e for e in parent['voices'][0]
             if request['task_type'] == 'continuation' or e['id'] in locked} if parent else {}
    center = sum(data['register'])//2
    notes, events = [], []
    for i, (eid, duration) in enumerate(zip(data['event_ids'], durations, strict=True)):
        if eid in fixed:
            events.append(fixed[eid])
            notes.append(key(fixed[eid]))
            continue
        step = predict(model, context(notes, i, durations, center), rng)
        pitch = (notes[-1] if notes else center)+step
        events.append(dict(pitch=pitch, duration=duration, id=eid))
        notes.append(pitch)
    return build_score([events])


def main():
    batch = json.load(sys.stdin)
    output = []
    for request in batch['requests']:
        started = time.perf_counter_ns()
        cpu = time.process_time_ns()
        score = generate(batch['model'], request)
        output.append(dict(score=score, cpu_ns=time.process_time_ns()-cpu, elapsed_ns=time.perf_counter_ns()-started))
    json.dump(output, sys.stdout, allow_nan=False)


if __name__ == '__main__':
    main()
