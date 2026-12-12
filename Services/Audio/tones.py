"""从 TU Berlin 特征表与长笛、大提琴单音分音测量核对声功率级。"""
import argparse
import csv
import hashlib
from io import BytesIO, StringIO
import json
from math import isfinite, log10
from pathlib import Path
import re
from statistics import fmean, median
from zipfile import ZipFile

import h5py
import numpy as np

from directivity import angular_separation, check, prediction


FEATURES = '6fc7085c5d2454f7a205329490c48b67b01e6d68fb0535ced158680c3edbb68b'
FLUTE = 'Transverse flute modern'
CELLO = 'Cello modern'
TONES = '98525ac61faf13d57b4f4225d362851b50447e34fcb093aabd91cd1bee73a058'
PREFIX = '1a_DirectivitiesSingleTones_SOFA/'


def midi(name):
    match = re.fullmatch(r'([a-g])(k?)(-?\d+)', name)
    check(match, f'pitch {name}')
    pitch = 'c d ef g a b'.index(match[1]) + bool(match[2])
    return 12 * (int(match[3]) + 1) + pitch


def feature_rows(path):
    data = path.read_bytes()
    check(hashlib.sha256(data).hexdigest() == FEATURES, 'audio features version')
    stream = StringIO(data.decode('utf-8-sig'))
    next(stream)
    reader = csv.DictReader(stream)
    check(reader.fieldnames[:7] == ['FILE', 'Label', 'Group', 'Era', 'Dynamic', 'Pitch', 'SoundPower in dB'],
          f'feature columns {reader.fieldnames[:7]}')
    entries = list(reader)
    check(len(entries) == 3305, 'feature inventory')
    return enumerate(entries, 3)


def features(path):
    records = {instrument: {'pp': {}, 'ff': {}} for instrument in (FLUTE, CELLO)}
    for line, row in feature_rows(path):
        name = row['Label']
        if name not in records:
            continue
        level, tone = row['Dynamic'], row['Pitch']
        check(row['FILE'].endswith(f'_{level}_{tone}'), f'feature label row {line}')
        reading = float(row['SoundPower in dB'])
        check(isfinite(reading) and tone not in records[name][level], f'feature duplicate {line}')
        records[name][level][tone] = dict(line=line, file=row['FILE'], midi=midi(tone), powerDb=reading)
    return records


def pairs(records, name):
    pp, ff = records[name]['pp'], records[name]['ff']
    keys = sorted(pp.keys() & ff.keys(), key=midi)
    diff = [ff[k]['powerDb'] - pp[k]['powerDb'] for k in keys]
    only_pp, only_ff = sorted(pp.keys() - ff.keys(), key=midi), sorted(ff.keys() - pp.keys(), key=midi)
    if name == FLUTE:
        check(len(keys) == 35 and only_pp == ['b6', 'c7', 'ck7', 'd7'] and only_ff == ['b5'], 'flute pairs')
    else:
        check(list(map(midi, keys)) == list(range(36, 92)) and not only_pp and not only_ff, 'cello pairs')
    check(abs(fmean(diff) - (6.9260159413 if name == FLUTE else 21.3971472555)) < 1e-8, 'dynamic contrast')
    return dict(pp=len(pp), ff=len(ff), common=len(keys), onlyPp=only_pp, onlyFf=only_ff,
                meanDb=fmean(diff), medianDb=median(diff), minDb=min(diff), maxDb=max(diff),
                differences=dict(zip(keys, diff, strict=True)))


def radiation(archive, member, tone):
    with BytesIO(archive.read(member)) as stream, h5py.File(stream, 'r') as source:
        note = int(source['MIDINote'][:].ravel()[0])
        tuning = float(source['SourceTuningFrequency'][:].ravel()[0])
        description = source.attrs['Description'].decode('utf-8')
        positions = np.asarray(source['ReceiverPosition'][:], dtype=float).reshape(-1, 3)
        freq = np.asarray(source['N'][:], dtype=float).ravel()
        pressure = np.asarray(source['Data.Real'][0], dtype=float)
        check(np.all(source['Data.Imag'][0] == 0), f'{tone} imaginary component')
        check(source['N'].attrs['Units'] == b'hertz' and b'in Pa' in source.attrs['Comment'], f'{tone} units')
        check(source['ReceiverPosition'].attrs['Units'] == b'degree, degree, metre', f'{tone} coordinates')
    check(note == midi(tone) and description.endswith('dynamic = ff') and tuning == 443, member)
    check(positions.shape == (32, 3) and np.allclose(positions[:, 2], 2.06), f'{tone} positions')
    check(len(freq) > 1 and freq[0] > 0 and np.all(np.diff(freq) > 0), f'{tone} frequencies')
    check(pressure.shape == (32, len(freq)) and np.all(np.isfinite(pressure)), f'{tone} shape')
    check(np.all(pressure[:, -1] == 0) and np.all(pressure[:, :-1] > 0), f'{tone} unavailable partials')
    energy = np.sum(pressure[:, :-1] ** 2, axis=1)
    estimate = 10 * log10(54.63 * float(np.mean(energy)) / (2e-5) ** 2)
    distances = angular_separation(positions)
    errors = []
    for i, actual in enumerate(energy):
        _, baseline, inferred = prediction(energy, distances[i], i)
        errors.append([10 * log10(p / actual) for p in (baseline, inferred)])
    return dict(member=member, midi=note, tuningHz=tuning, technique=None, description=description,
                bands=len(freq), unavailableHz=float(freq[-1]), frequenciesHz=freq[:-1].tolist(),
                squaredPressurePa2=energy.tolist(), estimateDb=estimate, errorsDb=errors), positions


def measure(archive, member, tone, feature):
    data, positions = radiation(archive, member, tone)
    check(data['midi'] == feature['midi'], member)
    return dict(member=member, midi=data['midi'], tuningHz=data['tuningHz'], technique=None,
                description=data['description'], featureLine=feature['line'], bands=data['bands'],
                unavailableHz=data['unavailableHz'], frequenciesHz=data['frequenciesHz'],
                squaredPressurePa2=data['squaredPressurePa2'], estimateDb=data['estimateDb'],
                measuredDb=feature['powerDb'], residualDb=data['estimateDb'] - feature['powerDb'],
                errorsDb=data['errorsDb']), positions


def instrument(archive, name, records):
    notes, grid = {}, None
    stem = name.replace(' ', '_')
    folder = f'{PREFIX}{stem}/'
    names = [n for n in archive.namelist() if n.startswith(folder) and n.endswith('.sofa')]
    members = {tone: f'{folder}{stem}_{tone}_singleTones.sofa' for tone in records}
    check(sorted(names) == sorted(members.values()), f'{name} file inventory')
    for tone, record in sorted(records.items(), key=lambda entry: entry[1]['midi']):
        notes[tone], position = measure(archive, members[tone], tone, record)
        if grid is None:
            grid = position
        check(np.array_equal(grid, position), f'{tone} direction grid')
    residuals = [row['residualDb'] for row in notes.values()]
    errors = np.asarray([row['errorsDb'] for row in notes.values()])
    size = sum(row['bands'] for row in notes.values())
    if name == CELLO:
        target, columns, sample, db = range(36, 92), 5166, 'a2', 92.5512309901
        mae, directions = 0.4034844274, [2.6321181430, 1.7971719839]
    else:
        target, columns, sample, db = range(59, 95), 1232, 'a4', 88.9095348244
        mae, directions = 0.1759377236, [2.8556240354, 2.6555262586]
    check([row['midi'] for row in notes.values()] == list(target) and size == columns, f'{name} range')
    check(abs(notes[sample]['estimateDb'] - db) < 1e-7, f'{name} reference level')
    summary = dict(notes=len(notes), partialColumns=size, missingCells=32 * len(notes),
                   biasDb=fmean(residuals), maeDb=fmean(map(abs, residuals)),
                   directionMaeDb=np.mean(np.abs(errors), axis=(0, 1)).tolist())
    check(abs(summary['maeDb'] - mae) < 1e-7 and
          np.allclose(summary['directionMaeDb'], directions, rtol=0, atol=1e-7), f'{name} errors {summary}')
    return dict(positions=grid.tolist(), summary=summary, notes=notes)


def single_tones(path, records):
    with path.open('rb') as file:
        check(hashlib.file_digest(file, 'sha256').hexdigest() == TONES, 'single tones version')
    with ZipFile(path) as archive:
        files = [n for n in archive.namelist() if n.startswith(PREFIX) and n.endswith('.sofa')]
        check(len(files) == 1469 and len({n.rsplit('/', 1)[0] for n in files}) == 42, 'archive coverage')
        return {name: instrument(archive, name, records[name]['ff']) for name in records}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('features', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--tones', type=Path)
    args = cli.parse_args()
    data = features(args.features)
    contrasts = {key: pairs(data, key) for key in data}
    report = dict(sha256=FEATURES, records=data, contrasts=contrasts)
    for label, summary in contrasts.items():
        print(label, {k: v for k, v in summary.items() if k != 'differences'}, flush=True)
    if args.tones:
        report['tonesSha256'] = TONES
        report['singleTones'] = single_tones(args.tones, data)
        for label, study in report['singleTones'].items():
            print(label, study['summary'])
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, allow_nan=False, indent=2)
