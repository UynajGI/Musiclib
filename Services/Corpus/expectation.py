"""逐听者交叉验证、逐源谱预测、非重叠时间窗口的独立复算。"""
import argparse
import csv
import hashlib
import io
import json
import math
import shlex
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from statistics import correlation, fmean, stdev, pvariance

from audit_report import Piece, check, fraction, load
from details import height


PEARCE = 'PearceEtAl' + '2010'
EXPERIMENTS = [
    (f'{PEARCE}/{PEARCE}.dat', 'c40b25349f847d0e33bd815231ba5bdf58ec8a8b6240e621a1c5cd8a370f3183'),
    ('OmigieEtAl2012/expt2_explicit.dat', 'c14c485589a5db182f7190679b3d6d618d819b94accd817c9ecd13f3d82c5a68')]


def trials(root, experiment):
    name, digest = EXPERIMENTS[experiment]
    raw = (root / 'data' / name).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == digest, name)
    text = raw.decode('utf-8-sig')
    if experiment == 0:
        rows = list(csv.DictReader(io.StringIO(text)))
    else:
        lines = [shlex.split(s) for s in text.splitlines() if s.strip()]
        header = ['row', *lines[0]]
        check(header.count('pitch') == 2, 'duplicate pitch fields')
        header[len(header) - 1 - header[::-1].index('pitch')] = 'stimulusPitch'
        rows = [dict(zip(header, cells, strict=True)) for cells in lines[1:]]
    for i, r in enumerate(rows, 1):
        r['fileOrder'] = i
        r['presentationOrder'] = None
        r['tonalContext'] = r.get('tonal.stability')
        r['missing'] = 'response NA' if r['response'] in ('NA', '') else None
        if r.get('valid', '1') != '1':
            r['missing'] = 'invalid'
        if not r['missing']:
            r['rating'] = float(r['response'])
            check(math.isfinite(r['rating']), f'nonfinite trial {i}')
    check((len(rows), len({r['subject'] for r in rows}), len({r['melody'] for r in rows})) ==
          [(1040, 40, 26), (2049, 23, 30)][experiment], 'experiment coverage')
    if experiment == 0:
        file_orders = defaultdict(list)
        for r in rows:
            file_orders[r['subject']].append(r['melody'])
        check(len(set(map(tuple, file_orders.values()))) == 1, 'Pearce file order')
    else:
        check(len({r['id'] for r in rows}) == 24 and len({(r['id'], r['gp']) for r in rows}) == 24,
              'listener identity')
        for r in rows:
            r['originalSubject'], r['subject'] = r['subject'], r['id']
    return rows


def cluster_error(errors):
    means = [fmean(v) for v in errors.values()]
    mse = fmean(means)
    half = 1.96 * stdev(means) / math.sqrt(len(means))
    return dict(groups=len(means), trials=sum(map(len, errors.values())), rmse=math.sqrt(mse),
                interval=[math.sqrt(max(0, mse - half)), math.sqrt(mse + half)])


def holdout(rows, key):
    errors = {name: defaultdict(list) for name in ('constant', 'conditional')}
    other = 'melody' if key == 'subject' else 'subject'
    split = {group: i % 5 for i, group in enumerate(sorted({r[key] for r in rows}))}
    for fold in range(5):
        train = [r for r in rows if split[r[key]] != fold]
        test = [r for r in rows if split[r[key]] == fold]
        check(not {r[key] for r in test} & {r[key] for r in train}, 'holdout leakage')
        mean = fmean(r['rating'] for r in train)
        bins = defaultdict(list)
        for r in train:
            bins[r[other]].append(r['rating'])
        for r in test:
            prediction = fmean(bins[r[other]]) if bins[r[other]] else mean
            errors['constant'][r[key]].append((r['rating'] - mean) ** 2)
            errors['conditional'][r[key]].append((r['rating'] - prediction) ** 2)
    return {name: cluster_error(err) for name, err in errors.items()}


def listeners(rows):
    valid = [r for r in rows if not r['missing']]
    subjects = defaultdict(list)
    for r in valid:
        subjects[r['subject']].append(r['rating'])
    result = dict(rows=len(rows), listeners=len(subjects), stimuli=len({r['melody'] for r in rows}),
                  missing=Counter(r['missing'] for r in rows if r['missing']),
                  n=len(valid), mean=fmean(r['rating'] for r in valid),
                  subjectSD=stdev(fmean(v) for v in subjects.values()),
                  byListener=holdout(valid, 'subject'), byStimulus=holdout(valid, 'melody'))
    for feature in ('information.content', 'entropy', 'probability'):
        selected = [r for r in valid if r.get(feature) not in (None, 'NA', '')]
        if selected:
            x = [float(r[feature]) for r in selected]
            result[feature] = dict(n=len(x), correlation=correlation(x, [r['rating'] for r in selected]))
    return result


def probe(row):
    return row['melody'], int(row['note'])


def group_transfer(train, test):
    check(not {r['id'] for r in train} & {r['id'] for r in test}, 'shared listener')
    mean = fmean(r['rating'] for r in train)
    by_position = defaultdict(list)
    for row in train:
        by_position[probe(row)].append(row['rating'])
    check(set(by_position) == {probe(row) for row in test}, 'different test positions')
    errors = {name: defaultdict(list) for name in ('constant', 'sameProbe')}
    for row in test:
        listener = row['id']
        errors['constant'][listener].append((row['rating'] - mean) ** 2)
        errors['sameProbe'][listener].append((row['rating'] - fmean(by_position[probe(row)])) ** 2)
    return {name: cluster_error(data) for name, data in errors.items()}


def omigie_table(rows):
    probes_by_type = {key: {probe(r) for r in rows if r['Expect'] == key} for key in ('E', 'U')}
    check(len(probes_by_type['E']) == len(probes_by_type['U']) == 43 and
          probes_by_type['E'].isdisjoint(probes_by_type['U']), 'expectancy groups')
    check(min(float(r['probability']) for r in rows if r['Expect'] == 'E') >
          max(float(r['probability']) for r in rows if r['Expect'] == 'U'), 'expectancy order')
    published = {'A': {'E': (2.04, 1.70), 'U': (2.53, 1.87)},
                 'C': {'E': (1.96, 1.16), 'U': (3.22, 1.77)}}
    groups, differences = {}, []
    for gp, sizes, percent, target in [('A', [507, 512], 98.7, -3.1745599325),
                                       ('C', [515, 515], 99.8, -7.8621362573)]:
        trials_by_person = defaultdict(lambda: defaultdict(list))
        for r in rows:
            if r['gp'] == gp:
                trials_by_person[r['id']][r['Expect']].append(r['rating'])
        check(len(trials_by_person) == 12 and all(set(person) == {'E', 'U'}
              for person in trials_by_person.values()), f'paired listeners {gp}')
        cells = {}
        for key, n in zip(('E', 'U'), sizes, strict=True):
            ratings = [v for person in trials_by_person.values() for v in person[key]]
            check(len(ratings) == n, f'table 4 count {gp}/{key}')
            mean, sd = published[gp][key]
            actual = dict(mean=fmean(ratings), sampleSD=stdev(ratings))
            printed = dict(mean=mean, sampleSD=sd)
            cells[key] = dict(n=len(ratings), observed=actual, printed=printed)
            for field, value in actual.items():
                if round(value, 2) != printed[field]:
                    differences.append(dict(group=gp, expect=key, field=field,
                                            rounded=round(value, 2), printed=printed[field]))
        deltas = [fmean(person['E']) - fmean(person['U']) for person in trials_by_person.values()]
        t = fmean(deltas) * math.sqrt(len(deltas)) / stdev(deltas)
        count = sum(cell['n'] for cell in cells.values())
        total = len(deltas) * sum(map(len, probes_by_type.values()))
        check(abs(t - target) < 1e-8 and round(100 * count / total, 1) == percent, f'paired t {gp}')
        groups[gp] = dict(cells=cells, valid=count, total=total, percent=100 * count / total,
                          pairedT=t, df=len(deltas) - 1)
    check(differences == [dict(group='C', expect='E', field='sampleSD', rounded=1.17, printed=1.16)],
          'table 4 differences')
    return dict(groups=groups, differences=differences)


def probes(rows):
    properties = ('onset', 'duration', 'pitch', 'stimulusPitch', 'probability', 'information.content', 'entropy')
    positions = defaultdict(list)
    for r in rows:
        check(not r['missing'] and r['probe'] == '1' and r['pitch'] == r['stimulusPitch'], 'probe metadata')
        positions[probe(r)].append(r)
    coverage = Counter(melody for melody, _ in positions)
    check(Counter(coverage.values()) == {2: 8, 3: 18, 4: 4}, 'sparse probe coverage')
    check(Counter(map(len, positions.values())) == {24: 71, 23: 15}, 'response coverage')
    by_group = {gp: [r for r in rows if r['gp'] == gp] for gp in ('A', 'C')}
    for gp, group in by_group.items():
        sizes = Counter(Counter(probe(r) for r in group).values())
        check(sizes == ({12: 73, 11: 13} if gp == 'A' else {12: 84, 11: 2}), f'{gp} coverage')
    differences = []
    for key, trials_at_note in positions.items():
        check(len({r['id'] for r in trials_at_note}) == len(trials_at_note), f'{key} repeated response')
        check(len({tuple(r[k] for k in properties) for r in trials_at_note}) == 1, f'{key} probe conflict')
        r = trials_at_note[0]
        p = float(r['probability'])
        check(0 < p <= 1, f'{key} probability')
        differences.append(abs(-math.log2(p) - float(r['information.content'])))
    check(max(differences) < 0.0005, 'information content disagrees with probability')
    grouped = list(positions.values())
    ratings = [fmean(r['rating'] for r in group) for group in grouped]
    correlations = {}
    for k, expected in [('probability', -0.6297568), ('information.content', 0.7541077), ('entropy', 0.2195927)]:
        correlations[k] = correlation([float(group[0][k]) for group in grouped], ratings)
        check(abs(correlations[k] - expected) < 1e-6, f'{k} by position')
    return dict(positions=len(positions), probesPerMelody=Counter(coverage.values()), table4=omigie_table(rows),
                maxInformationDifference=max(differences), byPosition=correlations,
                trainA_testC=group_transfer(by_group['A'], by_group['C']),
                trainC_testA=group_transfer(by_group['C'], by_group['A']))


def observations(piece):
    prior = None
    for i, event in enumerate(piece.score[0]):
        if event['pitch'] is None:
            prior = None
            continue
        pitch = height(event['pitch']) % 12
        t = piece.starts[0][i]
        offset = Fraction(piece.describe(0, t)['offsetAtTime'])
        yield i, pitch, prior, (offset == 0, offset.denominator == 1)
        prior = pitch


def smooth(counts):
    return [(counts[i] + 1) / (counts.total() + 12) for i in range(12)]


def entropy(ps):
    return -sum(p * math.log2(p) for p in ps)


def stimulus_scores(directory):
    digest = hashlib.sha256()
    scores = {}
    for path in sorted(directory.glob('*.mid'), key=lambda p: p.name):
        raw = path.read_bytes()
        digest.update(path.name.encode() + b'\0' + raw)
        check(raw[:18].hex() == '4d546864000000060001000100184d54726b' and
              int.from_bytes(raw[18:22], 'big') == len(raw) - 22 and
              raw[22:32].hex() == '00ff51030927c000c100' and raw[-4:].hex() == '00ff2f00',
              f'MIDI header or track length {path.name}')
        ticks = 24 if path.name == 'hymn_142A_b.mid' else 48
        body = raw[32:-4]
        check(body and len(body) % 8 == 0, f'event count {path.name}')
        notes = []
        for start in range(0, len(body), 8):
            pitch = body[start+2]
            check(pitch < 128 and body[start:start+8] == bytes([0, 145, pitch, 100, ticks, 129, pitch, 100]),
                  f'MIDI note at {path.name} byte {start+32}')
            notes.append(pitch)
        scores[path.stem] = notes
    check(digest.hexdigest() == 'feb5625b1f32b6b9a3169e6f67b53517f35b141174a72b283c44f59b256095c1',
          'Omigie experiment 2 MIDI inventory')
    check(Counter(map(len, scores.values())) == {32: 25, 48: 3, 64: 1, 30: 1}, 'MIDI lengths')
    check(len(scores) == 30 and sum(map(len, scores.values())) == 1038, 'MIDI coverage')
    return scores


def stimulus_responses(rows, scores):
    positions, items, groups = defaultdict(set), {}, defaultdict(list)
    for row in rows:
        name, number = probe(row)
        check(name in scores and 1 <= number <= len(scores[name]), 'probe address')
        check(scores[name][number-1] == int(row['pitch']) == int(row['stimulusPitch']) and
              int(row['onset']) == 700000 * (number - 1), f'probe at {name} note {number}')
        index = int(row['position'])
        order = positions[row['id']]
        check(1 <= index <= 86 and index not in order, 'duplicate or invalid position')
        order.add(index)
        key = name, number
        check(items.setdefault(row['item'], key) == key, 'item address conflict')
        groups[key].append(row)
    check(len(items) == len(groups) == 86 and len(positions) == 24, 'item coverage')
    complete = sum(len(order) == 86 for order in positions.values())
    missing = sum(86 - len(order) for order in positions.values())
    check((complete, missing) == (20, 15), 'position coverage')
    responses = {}
    for key, records in groups.items():
        by_group = {gp: [r['rating'] for r in records if r['gp'] == gp] for gp in ('A', 'C')}
        responses[key] = dict(item=records[0]['item'], n=len(records), mean=fmean(r['rating'] for r in records),
                              groups={gp: dict(n=len(vals), mean=fmean(vals)) for gp, vals in by_group.items()})
    return responses, dict(complete=complete, incomplete=len(positions)-complete, missing=missing)


def stimulus_context(notes, i):
    previous = notes[i-1] % 12 if i else None
    if i < 2:
        return previous, None
    distance = notes[i-1] - notes[i-2]
    return previous, (distance > 0) - (distance < 0)


def stimulus_forecast(scores, rows, out):
    responses, coverage = stimulus_responses(rows, scores)
    names = sorted(scores)
    numbers = {name: int(name.split('_')[1][:3]) for name in names}
    intervals = {name: tuple((b-a) % 12 for a, b in pairwise(notes)) for name, notes in scores.items()}
    check(len(set(numbers.values())) == len(set(intervals.values())) == 30, 'duplicate stimulus')
    losses, probes_by_model, folds = defaultdict(lambda: defaultdict(list)), defaultdict(list), []
    for fold in range(5):
        test = names[fold::5]
        train = [name for name in names if name not in test]
        for key in (numbers, intervals):
            check({key[n] for n in train}.isdisjoint(key[n] for n in test), 'stimulus leakage')
        prior, previous, direction = Counter(), defaultdict(Counter), defaultdict(Counter)
        for name in train:
            for i, midi in enumerate(scores[name]):
                last, motion = stimulus_context(scores[name], i)
                prior[midi % 12] += 1
                previous[last][midi % 12] += 1
                direction[motion][midi % 12] += 1
        held = sum(len(scores[name]) for name in test)
        ratings = sum(r['n'] for (name, _), r in responses.items() if name in test)
        folds.append(dict(fold=fold, train=train, test=test, trainNotes=prior.total(), testNotes=held, ratings=ratings))
        for name in test:
            previous_h = {}
            for i, midi in enumerate(scores[name]):
                last, motion = stimulus_context(scores[name], i)
                single, contour = smooth(previous[last]), smooth(direction[motion])
                mixture = [(a+b)/2 for a, b in zip(single, contour, strict=True)]
                response = responses.get((name, i+1))
                models = {}
                for model, ps in [('zero', smooth(prior)), ('previous', single), ('multi', mixture)]:
                    check(math.isclose(sum(ps), 1), 'stimulus normalization')
                    p, h = ps[midi % 12], entropy(ps)
                    bits = -math.log2(p)
                    delta = h - previous_h[model] if i else None
                    previous_h[model] = h
                    losses[model][name].append(bits)
                    models[model] = dict(p=p, bits=bits, entropy=h, delta=delta)
                    if response:
                        probes_by_model[model].append((bits, response))
                out.write(json.dumps(dict(fold=fold, melody=name, note=i+1, models=models,
                                          response=response)) + '\n')
    check([(r['trainNotes'], r['testNotes'], r['ratings']) for r in folds] == [
        (846,192,398), (814,224,432), (846,192,381), (798,240,431), (848,190,407)], 'stimulus split')
    estimates = {}
    for model, expected in [('zero', (3.5341091504, 0.1003513735, 0.2114051647)),
                            ('previous', (3.0578132622, 0.1014104077, 0.4272338104)),
                            ('multi', (3.1955896907, 0.0870046714, 0.3917990231))]:
        means = [fmean(losses[model][name]) for name in names]
        mean, half = fmean(means), 1.96 * stdev(means) / math.sqrt(len(means))
        bits, ratings = zip(*probes_by_model[model], strict=True)
        check(len(bits) == 86 and sum(r['n'] for r in ratings) == 2049, 'prediction alignment')
        corr = correlation(bits, [r['mean'] for r in ratings])
        by_group = {gp: correlation(bits, [r['groups'][gp]['mean'] for r in ratings]) for gp in ('A', 'C')}
        actual = mean, half, corr
        check(all(abs(a-b) < 1e-8 for a, b in zip(actual, expected, strict=True)), f'{model} estimates {actual}')
        estimates[model] = dict(meanBits=mean, interval=[mean-half, mean+half], correlation=corr, groups=by_group)
    return dict(folds=folds, predictions=sum(r['testNotes'] for r in folds), rated=len(responses),
                ratings=len(rows), positions=coverage, estimates=estimates)


def partition(corpus, entries):
    by_member = {e['source']['member']: e for e in entries}
    aliases, numbers = defaultdict(set), {}
    for row in load(corpus / 'manifest.json')['entries']:
        member = row['source']['member']
        aliases[member].add(str(row['bwv']).split('.')[0])
        numbers[row['number']] = by_member[member]['number']
    check(aliases.keys() == by_member.keys(), 'source inventory')
    groups, links = {}, defaultdict(set)
    for m, e in by_member.items():
        notes = [height(note['pitch']) for note in load(corpus / e['score'])['voices'][0]
                 if note['pitch'] is not None]
        intervals = tuple((b - a) % 12 for a, b in pairwise(notes))
        check(intervals, 'empty melody')
        groups[m] = aliases[m] | {intervals}
        for key in groups[m]:
            links[key].add(m)
    assigned, clusters = {}, []
    for member in sorted(groups):
        if member in assigned:
            continue
        component, pending = set(), {member}
        while pending:
            m = pending.pop()
            component.add(m)
            for key in groups[m]:
                pending.update(links[key] - component)
        label = min(k for m in component for k in aliases[m])
        held = int(hashlib.sha256(label.encode()).hexdigest(), 16) % 5 == 0
        assigned.update(dict.fromkeys(component, held))
        clusters.append(dict(label=label, heldOut=held,
                             numbers=sorted(by_member[m]['number'] for m in component)))
    train, test = ([e for m, e in by_member.items() if assigned[m] == held] for held in (False, True))
    keys = [set().union(*(groups[e['source']['member']] for e in rows)) for rows in (train, test)]
    check(train and test and keys[0].isdisjoint(keys[1]), 'BWV or melody overlap')
    for a, b in [(24, 108), (64, 67), (152, 348)]:
        check(any({numbers[a], numbers[b]}.issubset(c['numbers']) for c in clusters), f'melody {a}/{b}')
    return train, test, clusters


def forecast(corpus, entries, out):
    train, test, clusters = partition(corpus, entries)
    prior, context, meter = Counter(), defaultdict(Counter), defaultdict(Counter)
    for entry in train:
        for _, x, previous, phase in observations(Piece(corpus, entry)):
            prior[x] += 1
            context[previous][x] += 1
            meter[phase][x] += 1
    loss = defaultdict(list)
    for entry in test:
        previous_h = {}
        for i, x, previous, phase in observations(Piece(corpus, entry)):
            single, rhythm = smooth(context[previous]), smooth(meter[phase])
            multi = [(a + b) / 2 for a, b in zip(single, rhythm, strict=True)]
            for name, ps in [('zero', smooth(prior)), ('previous', single), ('multi', multi)]:
                check(math.isclose(sum(ps), 1), 'normalization')
                h = entropy(ps)
                delta = h - previous_h[name] if previous is not None else None
                previous_h[name] = h
                bits = -math.log2(ps[x])
                loss[name].append(bits)
                out.write(json.dumps(dict(member=entry['source']['member'], event=i, model=name,
                                          p=ps[x], bits=bits, entropy=h, delta=delta, response=None)) + '\n')
    check((len(clusters), len(train), len(test), prior.total()) == (292, 286, 64, 14351),
          'training coverage')
    mean_bits = {name: fmean(values) for name, values in loss.items()}
    for name, expected in [('zero', 3.410351284179242), ('previous', 2.665005982386426),
                           ('multi', 2.8960065478472123)]:
        check(len(loss[name]) == 3288 and math.isclose(mean_bits[name], expected, rel_tol=1e-12),
              f'held out {name}: {len(loss[name])} notes, {mean_bits[name]} bits')
    return dict(clusters=clusters, training=len(train), testing=len(test), trainNotes=prior.total(),
                heldOut=[e['number'] for e in test], predictions=len(loss['zero']), meanBits=mean_bits)


def windows(corpus, entries, out):
    counts, occupied, pairs, adjacent, partial = [], [], [], [], 0
    phase = defaultdict(list)
    for entry in entries:
        p = Piece(corpus, entry)
        downbeats = {fraction(m['start']) for m in p.measures}
        intervals = [(t, t + fraction(event['duration'])) for starts, line in zip(p.starts, p.score, strict=True)
                     for t, event in zip(starts, line, strict=True) if event['pitch'] is not None]
        attacks, releases = (sorted(v) for v in zip(*intervals, strict=True))
        local = []
        partial += p.end.denominator != 1
        for beat in range(int(p.end)):
            n = bisect_left(attacks, beat + 1) - bisect_left(attacks, beat)
            k = bisect_right(attacks, beat) - bisect_right(releases, beat)
            local.append(n)
            counts.append(n)
            phase['measureStart' if beat in downbeats else 'other'].append(n)
            occupied.append(k)
            pairs.append(math.comb(k, 2))
            out.write(json.dumps([entry['number'], beat, n, k, pairs[-1]]) + '\n')
        adjacent.extend(pairwise(local))
    lag_a, lag_b = zip(*adjacent, strict=True)
    mean = fmean(counts)
    observed = Counter(min(12, n) for n in counts)
    fitted = [math.exp(-mean) * mean ** k / math.factorial(k) for k in range(12)]
    fitted.append(1 - math.fsum(fitted))
    bins = [dict(k=str(i) if i < 12 else '12+', n=observed[i], probability=observed[i] / len(counts),
                 poisson=p, expected=p * len(counts)) for i, p in enumerate(fitted)]
    check(all(b['poisson'] >= 0 for b in bins) and math.isclose(sum(b['probability'] for b in bins), 1),
          'probability mass')
    check((len(counts), len(adjacent), partial) == (19142, 18792, 1), 'window coverage')
    return dict(windows=len(counts), discardedPartial=partial, attacks=Counter(counts), poissonBins=bins,
                phase={k: dict(n=len(v), mean=fmean(v)) for k, v in phase.items()},
                occupied=Counter(occupied), pairs=Counter(pairs), adjacent=len(adjacent),
                lagOne=correlation(lag_a, lag_b), mean=mean, variance=pvariance(counts),
                zeroObserved=counts.count(0) / len(counts), zeroPoisson=math.exp(-mean))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('corpus', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--listeners', type=Path)
    cli.add_argument('--stimuli', action='store_true', help='要求同时核对实验二的 30 份 MIDI')
    args = cli.parse_args()
    if args.stimuli and not args.listeners:
        cli.error('--stimuli requires --listeners')
    args.output.mkdir(parents=True, exist_ok=False)
    members = {}
    for row in load(args.corpus / 'manifest.json')['entries']:
        members.setdefault(row['source']['member'], row)
    check(len(members) == 350, 'source deduplication')
    with (args.output / 'probabilities.jsonl').open('w', encoding='utf-8') as stream:
        result = dict(bach=forecast(args.corpus, members.values(), stream))
    with (args.output / 'windows.jsonl').open('w', encoding='utf-8') as stream:
        result['windows'] = windows(args.corpus, members.values(), stream)
    if args.listeners:
        records = [trials(args.listeners, i) for i in range(len(EXPERIMENTS))]
        result['listeners'] = {exp[0]: listeners(rows) for exp, rows in zip(EXPERIMENTS, records, strict=True)}
        result['groups'] = {gp: listeners([r for r in records[1] if r['gp'] == gp]) for gp in ('A', 'C')}
        check([result['groups'][g]['rows'] for g in ('A', 'C')] == [1019, 1030], 'cohort sizes')
        result['omigie'] = probes(records[1])
        midi = args.listeners / 'data/OmigieEtAl2012/stimuli/expt2_explicit/midi'
        if args.stimuli or midi.is_dir():
            scores = stimulus_scores(midi)
            with (args.output / 'stimuli.jsonl').open('w', encoding='utf-8') as stream:
                result['stimuli'] = stimulus_forecast(scores, records[1], stream)
    (args.output / 'summary.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result))
