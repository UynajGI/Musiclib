"""从 TUI 三个房间的实测双耳响应复算到达差、带内能量与配器比例。"""
import argparse
from collections import defaultdict
import hashlib
from io import BytesIO
import json
import math
from pathlib import Path
from statistics import fmean
from zipfile import ZipFile

import numpy as np
from scipy.io import loadmat


DIGEST = '912b5e2f4302e3145e84e4efd63adb4220bf19c59d02e9e68e06d0b2cde61c17'
ROOMS = {'lab_brirs': 22050, 'reha_brirs': 22050, 'tvstudio_brirs': 44100}
RATE = 44100
BANDS = [(125, 500), (500, 2000)]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def measure(signal):
    n = len(signal)
    peak = max(abs(signal))
    check(peak > 0 and np.isfinite(signal).all(), 'empty or nonfinite channel')
    arrival = int(np.argmax(abs(signal) >= peak / 10))
    f = np.fft.rfftfreq(n, d=1 / RATE)
    squared = abs(np.fft.rfft(signal)) ** 2
    power = squared / n
    power[1:-1] *= 2
    total = float(signal @ signal)
    check(n % 2 == 0 and math.isclose(float(power.sum()), total, rel_tol=1e-10), 'Parseval')
    energy, gain = [], []
    for lo, hi in BANDS:
        selected = (lo <= f) & (f < hi)
        energy.append(float(power[selected].sum()))
        gain.append(float(squared[selected].mean()))
    check(min(energy) > 0, 'silent band')
    return dict(arrival=arrival, total=total, energy=energy, gainSquared=gain)


def contrast(near, far):
    distance = far['distance'] - near['distance']
    check(distance > 0 and all(near[k] == far[k] for k in ('room', 'azimuth', 'sensor', 'ear')),
          'invalid comparison')
    expected_delay = distance / 100 / 343 * RATE
    observed_delay = far['arrival'] - near['arrival']
    expected_db = 20 * math.log10(near['distance'] / far['distance'])
    observed_db = [10 * math.log10(f / n) for f, n in zip(far['energy'], near['energy'], strict=True)]
    return dict(reference=near['row'], observedSamples=observed_delay, predictedSamples=expected_delay,
                errorMs=(observed_delay - expected_delay) * 1000 / RATE, observedDb=observed_db,
                predictedDb=expected_db, errorDb=[x - expected_db for x in observed_db])


def room_rows(archive, room, levels):
    data = loadmat(BytesIO(archive.read(room + '.mat')), simplify_cells=True)[room]
    check(data['fs'] == RATE, f'{room} sampling rate')
    positions = list(zip(map(float, data['azimuth']), map(float, data['distance']), strict=True))
    check(len(positions) == 32 and all(math.isfinite(a) and d > 0 for a, d in positions), 'positions')
    check({d for _, d in positions} <= {60, 95, 130, 165, 200}, f'{room} distance')
    groups = defaultdict(list)
    for sensor in ('inear', 'btear'):
        for ear in ('left', 'right'):
            samples = np.asarray(data[sensor][ear], dtype=np.float64)
            check(samples.shape == (32, ROOMS[room]), f'{room} dimensions')
            for i, ((azimuth, distance), signal) in enumerate(zip(positions, samples, strict=True), 1):
                r = measure(signal)
                power = [sum(v[k] for v in levels) * g for k, g in enumerate(r['gainSquared'])]
                r.update(room=room, row=i, sensor=sensor, ear=ear, azimuth=azimuth, distance=distance,
                         received=power, blend=power[1] / sum(power), comparison=None)
                groups[azimuth, sensor, ear].append(r)
    for rows in groups.values():
        near = min(rows, key=lambda r: r['distance'])
        for r in rows:
            if r['distance'] > near['distance']:
                r['comparison'] = contrast(near, r)
            yield r


def summarize(rows):
    comparisons = [r['comparison'] for r in rows if r['comparison'] is not None]
    check(len(rows) == 128 and len(comparisons) == 64, 'coverage')
    return dict(channels=len(rows), compared=len(comparisons),
                delayMaeMs=fmean(abs(c['errorMs']) for c in comparisons),
                bandMaeDb=[fmean(abs(c['errorDb'][i]) for c in comparisons) for i in range(len(BANDS))],
                meanBlend=fmean(r['blend'] for r in rows))


def study(path, levels):
    with path.open('rb') as file:
        check(hashlib.file_digest(file, 'sha256').hexdigest() == DIGEST, 'archive hash')
    check(levels == [[1, 3], [2, 2]], 'Orchestra.doubling')
    result = dict(sha256=DIGEST, rate=RATE, distanceUnitAssumption='cm', speedMetresPerSecond=343,
                  referencePa=None, bandsHz=BANDS, levels=levels, dryBlend=5 / 8, rows=[], summary={})
    with ZipFile(path) as archive:
        for room in ROOMS:
            rows = list(room_rows(archive, room, levels))
            result['summary'][room] = summarize(rows)
            result['rows'].extend(rows)
    row = next(r for r in result['rows'] if r['comparison'])
    try:
        contrast(row, {**row, 'azimuth': row['azimuth'] + 1, 'distance': row['distance'] + 35})
    except ValueError:
        return result
    raise ValueError('azimuth control')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('bands', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    result = study(args.archive, json.loads(args.bands.read_text(encoding='utf-8')))
    with args.output.open('x', encoding='utf-8') as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
    print(json.dumps(result['summary']))
