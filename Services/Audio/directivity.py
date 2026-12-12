"""长笛与大提琴三分之一倍频程声压的逐方向留出和配器复算。"""
import argparse
import hashlib
from io import BytesIO
import json
from pathlib import Path
from zipfile import ZipFile

import h5py
import numpy as np

from brir import BANDS, check


DIGEST = '1e817125a488e16a0b136d1f1474e18ac343d2aad43757ec49eb5de8ccb86318'
PREFIX = '1b_Directivities3rdOctave_SOFA/'
INSTRUMENTS = [('Transverse_flute_modern', 11, 88.55137531), ('Cello_modern', 5, 79.90754615)]


def dataset(archive, instrument, missing, maximum):
    name = PREFIX + instrument + '_3rdOctave.sofa'
    with BytesIO(archive.read(name)) as stream, h5py.File(stream, 'r') as f:
        positions = np.asarray(f['ReceiverPosition'][:], dtype=float).reshape(-1, 3)
        centers = np.asarray(f['N'][:], dtype=float).ravel()
        measured = np.asarray(f['Data.Real'][0], dtype=float)
        check(np.all(f['Data.Imag'][0] == 0), f'{name} imaginary component')
        tuning = float(f['SourceTuningFrequency'][:].ravel()[0])
        peak = float(f['MaxSoundPressureLevel'][:].ravel()[0])
    check(positions.shape == (32, 3) and np.allclose(positions[:, 2], 2.06), f'{name} positions')
    check(len(centers) == 31 and np.all(np.diff(centers) > 0), f'{name} center frequencies')
    check(measured.shape == (32, 31) and np.all(np.isfinite(measured)), f'{name} pressures')
    check(np.all(measured[:, :missing] == 0) and np.all(measured[:, missing:] > 0), f'{name} coverage')
    check(tuning == 443 and abs(peak - maximum) < 0.0001, f'{name} metadata')
    return positions, centers, measured, dict(member=name, tuningHz=tuning, maxSPL=peak,
                                             missingHz=centers[:missing].tolist())


def angular_separation(positions):
    azimuth, elevation = np.deg2rad(positions[:, :2]).T
    vectors = np.column_stack([np.cos(elevation) * np.cos(azimuth),
                               np.cos(elevation) * np.sin(azimuth), np.sin(elevation)])
    angles = np.arccos(np.clip(vectors @ vectors.T, -1, 1))
    np.fill_diagonal(angles, np.inf)
    check(np.min(angles) > 1e-6, 'duplicate direction')
    return angles


def prediction(squared, distances, i):
    train = np.flatnonzero(np.arange(len(squared)) != i)
    order = np.argsort(np.round(distances[train], 12), kind='stable')
    neighbors = train[order[:3]]
    check(i not in neighbors and len(train) == 31, 'test direction in training')
    baseline = squared[train].mean(axis=0)
    estimate = np.average(squared[neighbors], axis=0, weights=1 / distances[neighbors])
    return neighbors, baseline, estimate


def evaluate(positions, centers, measured, missing, report):
    squared = measured[:, missing:] ** 2
    freq = centers[missing:]
    cells = [(lo <= freq) & (freq < hi) for lo, hi in BANDS]
    check(all(np.any(cell) for cell in cells), 'empty orchestral band')
    report['bandsHz'] = [freq[cell].tolist() for cell in cells]
    angles = angular_separation(positions)
    ranked = np.sort(np.round(angles, 12), axis=1)
    report['tiedThird'] = np.flatnonzero(ranked[:, 2] == ranked[:, 3]).tolist()
    rows, gains, errors = [], [], []
    for i, position in enumerate(positions):
        near, mean, estimate = prediction(squared, angles[i], i)
        actual = squared[i]
        predicted = np.stack((mean, estimate))
        error = 10 * np.log10(predicted / actual)
        powers = np.stack((mean, estimate, actual))
        bands = np.column_stack([powers[:, cell].sum(axis=1) for cell in cells])
        relative = bands / bands[0]
        rows.append(dict(direction=i, position=position.tolist(), neighbors=near.tolist(),
                         errorDb=error.tolist(), powerRatios=relative.tolist()))
        gains.append(relative)
        errors.append(np.abs(error))
    altered = squared.copy()
    altered[0] *= 4
    for x, y in zip(prediction(altered, angles[0], 0), prediction(squared, angles[0], 0), strict=True):
        check(np.array_equal(x, y), 'leaked withheld pressure')
    report.update(cells=int(squared.size), maeDb=np.mean(errors, axis=(0, 2)).tolist(),
                  maeByHz=np.mean(errors, axis=0).tolist())
    return rows, np.stack(gains)


def study(path, levels):
    with path.open('rb') as file:
        check(hashlib.file_digest(file, 'sha256').hexdigest() == DIGEST, 'SOFA digest')
    check(levels == [[1, 3], [2, 2]], 'Orchestra.doubling')
    results, summary, loc, grids, gains = {}, {}, [], [], []
    with ZipFile(path) as archive:
        check(sum(n.endswith('.sofa') for n in archive.namelist()) == 42, 'SOFA inventory')
        for name, missing, peak in INSTRUMENTS:
            positions, centers, measured, meta = dataset(archive, name, missing, peak)
            loc.append(positions)
            grids.append(centers)
            results[name], ratio = evaluate(positions, centers, measured, missing, meta)
            gains.append(ratio)
            summary[name] = meta
    check(np.array_equal(loc[0], loc[1]) and np.array_equal(grids[0], grids[1]), 'unaligned instruments')
    contribution = np.stack(gains) * np.asarray(levels)[:, None, None, :]
    received = contribution.sum(axis=0)
    blend = received[:, :, 1] / received.sum(axis=2)
    check(np.allclose(blend[:, 0], 5 / 8) and np.all((blend > 0) & (blend < 1)), 'power fractions')
    summary['blend'] = dict(mean=blend.mean(axis=0).tolist(),
                            mae=np.abs(blend[:, :2] - blend[:, 2:3]).mean(axis=0).tolist())
    return dict(sha256=DIGEST, levels=levels, bandsHz=BANDS, centersHz=grids[0].tolist(),
                methods=['isotropic', 'threeNeighbors', 'observed'], summary=summary,
                instruments=results, received=received.tolist(), blend=blend.tolist())


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('bands', type=Path)
    cli.add_argument('output', type=Path)
    opts = cli.parse_args()
    data = study(opts.archive, json.loads(opts.bands.read_text(encoding='utf-8')))
    with opts.output.open('x', encoding='utf-8') as output:
        json.dump(data, output, allow_nan=False, indent=2)
    print(json.dumps(data['summary']))
