"""按完整旋律的相邻半音差排除重复刺激，双向核对两项旋律预期实验。"""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import pairwise
from math import fsum, isclose
from pathlib import Path
from statistics import fmean

import expectation
from audit_report import check


COMMIT = 'fec00dc0d3263029e2a72c7d70d0ad3231c25afd'
PEARCE_MIDI = '59bacb87692aa5d3e0fecba90258031dd6f163f8bd79e9da01d2b29c48e9e5f6'
SHARED = {f'hymn_{n:03}_b' for n in (54, 73, 81, 127, 163, 190, 213, 233)}


def pearce_track(name, raw):
    setup = '00ff51030f424000c104' if name == 'hymn_291_b' else '00ff510307a12000c104'
    check(raw[:18].hex() == '4d546864000000060001000100184d54726b' and
          int.from_bytes(raw[18:22], 'big') == len(raw)-22 and raw[22:32].hex() == setup and
          raw[-4:].hex() == '00ff2f00', f'{name} MIDI header')
    data = raw[32:-4]
    check(data and len(data) % 8 == 0, f'{name} MIDI length')
    notes = []
    for start in range(0, len(data), 8):
        delta, on, pitch, attack, ticks, off, end, release = data[start:start+8]
        check((delta, on, off) == (0, 145, 129) and pitch == end < 128 and 0 < attack < 128 and
              release < 128 and ticks in (24, 48), f'{name} MIDI note {start//8+1}')
        notes.append((pitch, ticks))
    return notes


def pearce_scores(directory, names):
    paths = sorted(directory.glob('*.mid'), key=lambda p: p.name)
    excluded = [p.stem for p in paths if p.stem not in names]
    check(excluded == ['hymn_092_b', 'hymn_296_b'] and len(paths) == 28, 'Pearce inventory')
    digest = hashlib.sha256()
    scores, lengths = {}, Counter()
    for path in paths:
        if path.stem not in names:
            continue
        raw = path.read_bytes()
        digest.update(path.name.encode() + b'\0' + raw)
        notes = pearce_track(path.stem, raw)
        scores[path.stem] = [p for p, _ in notes]
        lengths.update(t for _, t in notes)
    check(digest.hexdigest() == PEARCE_MIDI, 'Pearce MIDI digest')
    check(scores.keys() == names and lengths == {48: 1006, 24: 32}, 'Pearce duration counts')
    return scores, dict(excluded=excluded, ticks=lengths, sha256=PEARCE_MIDI)


def pearce_trials(rows, scores):
    missing, orders = 0, defaultdict(list)
    for row in rows:
        name, note = expectation.probe(row)
        where = f'Pearce line {row["fileOrder"] + 1} {name} note {note}'
        check(name in scores and 2 <= note <= len(scores[name]) and row['probe'] == '1', f'{where} probe')
        check(scores[name][note-1] == int(row['pitch']), f'{where} pitch')
        onset = int(row['onset'])
        check(onset == (note-1)*1000000 and int(row['duration']) == int(row['ioi']) == 1000000,
              f'{where} onset or duration')
        orders[row['subject']].append(name)
        absent = row['response'] == 'NA'
        check(absent == (row['time'] == 'NA') == (row['rt'] == 'NA') == bool(row['missing']),
              f'{where} missing fields')
        if absent:
            missing += 1
            continue
        check(Fraction(int(row['time'])-onset, 1000) == Fraction(row['rt']), f'{where} response time')
    check(len(orders) == 40 and all(sorted(seq) == sorted(scores) for seq in orders.values()),
          'Pearce listener coverage')
    check(len(set(map(tuple, orders.values()))) == 1 and missing == 16, 'Pearce order and missing count')
    return dict(fileOrders=1, missing=missing, responseTimes=len(rows)-missing)


def load_studies(repo):
    pearce, omigie = (expectation.trials(repo, i) for i in (0, 1))
    p_scores, inventory = pearce_scores(repo / 'data' / expectation.PEARCE / 'stimuli',
                                        {r['melody'] for r in pearce})
    p_checks = pearce_trials(pearce, p_scores)
    o_scores = expectation.stimulus_scores(repo / 'data/OmigieEtAl2012/stimuli/expt2_explicit/midi')
    _, o_checks = expectation.stimulus_responses(omigie, o_scores)
    orders = defaultdict(list)
    for row in omigie:
        orders[row['id']].append((int(row['position']), row['item']))
    sequences = {tuple(item for _, item in sorted(order)) for order in orders.values()}
    check(len(sequences) == 24, 'Omigie position orders')
    info = dict(pearce=dict(midi=inventory, **p_checks), omigie=dict(positionOrders=len(sequences), **o_checks))
    return dict(pearce=p_scores, omigie=o_scores), dict(pearce=pearce, omigie=omigie), info


def intervals(notes):
    return tuple(b-a for a, b in pairwise(notes))


def shared_melodies(scores):
    indexed = {}
    for study, melodies in scores.items():
        indexed[study] = {intervals(notes): name for name, notes in melodies.items()}
        check(len(indexed[study]) == len(melodies), f'duplicate sequence in {study}')
    p, o = indexed['pearce'], indexed['omigie']
    shared = [(p[key], o[key]) for key in p.keys() & o.keys()]
    check({a for a, _ in shared} == SHARED and all(a == b and scores['pearce'][a] == scores['omigie'][b]
                                                   for a, b in shared), 'shared melodies')
    return sorted(a for a, _ in shared)


def observations(study, rows, scores):
    data = []
    for r in rows:
        if r['missing']:
            continue
        name, note = expectation.probe(r)
        notes = scores[name]
        check(2 <= note <= len(notes) and int(r['pitch']) == notes[note-1], f'{study} {name} note {note}')
        rating = r['rating']
        check(1 <= rating <= 7 and float(r['response']) == rating, f'{study} rating')
        data.append((name, note, abs(notes[note-1] - notes[note-2]), 8-rating if study == 'pearce' else rating))
    return data


def common_probe(observed):
    probes = [{(name, n) for name, n, _, _ in rows} for rows in observed.values()]
    common = set.intersection(*probes)
    check(common == {('hymn_127_b', 46)}, 'shared probes')
    result = dict(melody='hymn_127_b', note=46)
    for study, rows in observed.items():
        values = [y for name, n, _, y in rows if (name, n) in common]
        result[study] = dict(n=len(values), mean=fmean(values))
    check(result['pearce'] == dict(n=40, mean=3.775) and result['omigie'] == dict(n=23, mean=58/23),
          'common probe rating direction')
    return result


def fit(train):
    x_mean, y_mean = (fmean(row[i] for row in train) for i in (2, 3))
    slope = fsum((x-x_mean)*(y-y_mean) for _, _, x, y in train) / fsum((x-x_mean)**2 for _, _, x, _ in train)
    return dict(constant=y_mean, slope=slope, intercept=y_mean-slope*x_mean)


def verify_split(train_scores, test_scores):
    train = {intervals(notes) for notes in train_scores.values()}
    for name, notes in test_scores.items():
        check(intervals(notes) not in train, f'interval leakage {name}')


def transfer(source, target, scores, observed):
    train = observed[source]
    model = fit(train)
    blocked = {intervals(notes) for notes in scores[source].values()}
    held = {name: notes for name, notes in scores[target].items() if intervals(notes) not in blocked}
    verify_split(scores[source], held)
    test = [r for r in observed[target] if r[0] in held]
    check({r[0] for r in test} == held.keys(), f'{target} test coverage')
    errors = {method: defaultdict(list) for method in ('constant', 'linear')}
    probes = defaultdict(set)
    for name, note, x, y in test:
        probes[name].add(note)
        errors['constant'][name].append((model['constant']-y)**2)
        errors['linear'][name].append((model['intercept']+model['slope']*x-y)**2)
    by_melody = [dict(melody=name, positions=sorted(probes[name]), n=len(errors['linear'][name]),
                      mse={k: fmean(v[name]) for k, v in errors.items()}) for name in sorted(held)]
    return dict(train=source, target=target, trainingTrials=len(train), trainingMelodies=sorted(scores[source]),
                excluded=sorted(scores[target].keys()-held.keys()), testPositions=sum(map(len, probes.values())),
                model=model, byMelody=by_melody, **{k: expectation.cluster_error(v) for k, v in errors.items()})


def verify_estimates(result):
    expected = {'pearce': ((1024, 22, 59, 1406), (0.0995157318442737, 3.412821378727967,
                           2.2799596893862346, 2.0976645819021607, 2.0399680131990383, 2.1538161252665704)),
                'omigie': ((2049, 18, 18, 709), (0.17213795883138877, 2.0015389142482065,
                           2.269795014869401, 2.0268259820699575, 1.809205265153335, 2.2232461473550664))}
    counts, values = expected[result['train']]
    model, linear = result['model'], result['linear']
    actual = (model['slope'], model['intercept'], result['constant']['rmse'], linear['rmse'], *linear['interval'])
    check((result['trainingTrials'], linear['groups'], result['testPositions'], linear['trials']) == counts and
          set(result['excluded']) == SHARED, f'{result["train"]} split')
    check(all(isclose(a, b, rel_tol=0, abs_tol=1e-10) for a, b in zip(actual, values, strict=True)),
          f'{result["train"]} estimates {actual}')


def study(scores, rows, info):
    shared = shared_melodies(scores)
    observed = {k: observations(k, records, scores[k]) for k, records in rows.items()}
    studies = {}
    for i, name in enumerate(('pearce', 'omigie')):
        studies[name] = dict(**info[name], dataSha256=expectation.EXPERIMENTS[i][1],
                             melodies=len(scores[name]), notes=sum(map(len, scores[name].values())),
                             listeners=len({r['subject'] for r in rows[name]}), valid=len(observed[name]),
                             scale='8-response' if name == 'pearce' else 'response',
                             presentationOrder=None, missingReason=None)
    transfers = [transfer(a, b, scores, observed) for a, b in [('pearce', 'omigie'), ('omigie', 'pearce')]]
    for direction in transfers:
        verify_estimates(direction)
    return dict(commit=COMMIT, studies=studies, listenerOverlap=None, shared=shared,
                commonProbe=common_probe(observed), transfers=transfers)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('repo', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    result = study(*load_studies(args.repo))
    with args.output.open('x', encoding='utf-8') as stream:
        json.dump(result, stream, indent=2)
        stream.write('\n')
    for record in result['transfers']:
        print(record['train'], record['target'], record['testPositions'], record['constant'], record['linear'])
