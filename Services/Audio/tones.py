"""从 TU Berlin 特征表与大提琴单音分音测量核对声功率级。"""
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
PREFIX = '1a_DirectivitiesSingleTones_SOFA/Cello_modern/'


def midi(name):
    match = re.fullmatch(r'([a-g])(k?)(-?\d+)', name)
    check(match, f'pitch {name}')
    pitch = 'c d ef g a b'.index(match[1]) + bool(match[2])
    return 12 * (int(match[3]) + 1) + pitch


def features(path):
    data = path.read_bytes()
    check(hashlib.sha256(data).hexdigest() == FEATURES, 'audio features version')
    stream = StringIO(data.decode('utf-8-sig'))
    next(stream)
    reader = csv.DictReader(stream)
    check(reader.fieldnames[:7] == ['FILE', 'Label', 'Group', 'Era', 'Dynamic', 'Pitch', 'SoundPower in dB'],
          f'feature columns {reader.fieldnames[:7]}')
    entries = list(reader)
    check(len(entries) == 3305, 'feature inventory')
    records = {instrument: {'pp': {}, 'ff': {}} for instrument in (FLUTE, CELLO)}
    for line, row in enumerate(entries, 3):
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


def measure(archive, tone, feature):
    member = f'{PREFIX}Cello_modern_{tone}_singleTones.sofa'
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
    check(note == feature['midi'] and description.endswith('dynamic = ff') and tuning == 443, member)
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
                featureLine=feature['line'], bands=len(freq), unavailableHz=float(freq[-1]),
                frequenciesHz=freq[:-1].tolist(), squaredPressurePa2=energy.tolist(),
                estimateDb=estimate, measuredDb=feature['powerDb'], residualDb=estimate - feature['powerDb'],
                errorsDb=errors), positions


def cello(path, digest, records):
    with path.open('rb') as file:
        check(hashlib.file_digest(file, 'sha256').hexdigest() == digest, 'single tones version')
    notes, grid = {}, None
    with ZipFile(path) as archive:
        names = [n for n in archive.namelist() if n.startswith(PREFIX) and n.endswith('.sofa')]
        check(len(names) == 56, 'cello inventory')
        for tone, record in sorted(records.items(), key=lambda entry: entry[1]['midi']):
            notes[tone], position = measure(archive, tone, record)
            if grid is None:
                grid = position
            check(np.array_equal(grid, position), f'{tone} direction grid')
    residuals = [row['residualDb'] for row in notes.values()]
    errors = np.asarray([row['errorsDb'] for row in notes.values()])
    size = sum(row['bands'] for row in notes.values())
    check(size == 5166 and abs(notes['a2']['estimateDb'] - 92.5512309901) < 1e-7, 'cello coverage')
    summary = dict(notes=len(notes), partialColumns=size, missingCells=32 * len(notes),
                   biasDb=fmean(residuals), maeDb=fmean(map(abs, residuals)),
                   directionMaeDb=np.mean(np.abs(errors), axis=(0, 1)).tolist())
    return dict(sha256=digest, positions=grid.tolist(), summary=summary, notes=notes)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('features', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--tones', nargs=2, metavar=('ARCHIVE', 'SHA256'))
    args = cli.parse_args()
    data = features(args.features)
    contrasts = {key: pairs(data, key) for key in data}
    report = dict(sha256=FEATURES, records=data, contrasts=contrasts)
    for label, summary in contrasts.items():
        print(label, {k: v for k, v in summary.items() if k != 'differences'}, flush=True)
    if args.tones:
        report['cello'] = cello(Path(args.tones[0]), args.tones[1], data[CELLO]['ff'])
        print(report['cello']['summary'])
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(report, out, allow_nan=False, indent=2)
