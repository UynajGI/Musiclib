"""Berg（1985）实验四，表 2、3 的前向、后向和联合掩蔽阈值。"""
import argparse
import json
from math import isfinite, log10, sqrt
from pathlib import Path
from statistics import fmean

from streaming import check


BANDS = {2: [0.5, 2000], 3: [2000, 8000]}
EARS = {2: ('NoSo', 'NoSπ', 'NoSm'), 3: ('NoSo', 'NoSm')}
DURATIONS = (300, 3)
LISTENERS = (1, 2)
OUTCOMES = ('forward', 'backward', 'combined')
# 表号、耳间条件、前后噪声时长（ms）、两位听者的前向／后向／联合阈值（dB SL）。
ROWS = (
    (2, 'NoSo', 300, 300, (34.1, 33.5, 38.0), (34.3, 27.9, 36.7)),
    (2, 'NoSo', 300,   3, (34.1, 28.8, 34.1), (34.3, 22.0, 34.2)),
    (2, 'NoSo',   3, 300, (24.3, 33.5, 37.4), (24.9, 27.9, 34.1)),
    (2, 'NoSo',   3,   3, (24.3, 28.8, 30.8), (24.9, 22.0, 28.7)),
    (2, 'NoSπ', 300, 300, (26.8, 13.0, 28.6), (21.9, 14.4, 25.4)),
    (2, 'NoSπ', 300,   3, (26.8, 14.2, 25.3), (21.9, 16.1, 23.3)),
    (2, 'NoSπ',   3, 300, (23.0, 13.0, 25.1), (21.6, 14.4, 23.2)),
    (2, 'NoSπ',   3,   3, (23.0, 14.2, 23.9), (21.6, 16.1, 21.7)),
    (2, 'NoSm', 300, 300, (28.7, 16.7, 32.4), (25.2, 18.5, 31.8)),
    (2, 'NoSm', 300,   3, (28.7, 12.4, 28.5), (25.2, 16.4, 26.8)),
    (2, 'NoSm',   3, 300, (22.1, 16.7, 28.7), (21.0, 18.5, 26.8)),
    (2, 'NoSm',   3,   3, (22.1, 12.4, 26.3), (21.0, 16.4, 27.7)),
    (3, 'NoSo', 300, 300, (43.2, 42.5, 46.3), (45.8, 45.4, 49.4)),
    (3, 'NoSo', 300,   3, (43.2, 35.6, 45.1), (45.8, 38.0, 49.0)),
    (3, 'NoSo',   3, 300, (29.1, 42.5, 47.8), (36.2, 45.4, 49.2)),
    (3, 'NoSo',   3,   3, (29.1, 35.6, 47.7), (36.2, 38.0, 48.5)),
    (3, 'NoSm', 300, 300, (37.1, 27.4, 44.4), (39.4, 26.8, 46.3)),
    (3, 'NoSm', 300,   3, (37.1, 21.8, 41.0), (39.4, 25.6, 43.9)),
    (3, 'NoSm',   3, 300, (25.7, 27.4, 47.1), (30.0, 26.8, 45.7)),
    (3, 'NoSm',   3,   3, (25.7, 21.8, 43.2), (30.0, 25.6, 46.8)),
)


def thresholds(rows):
    expected = [(t, ear, f, b) for t, ears in EARS.items() for ear in ears for f in DURATIONS for b in DURATIONS]
    keys = [r[:4] for r in rows]
    check(len(keys) == len(set(keys)), 'duplicate table row')
    check(keys == expected, 'table conditions or order')
    series = {name: {i: {} for i in LISTENERS} for name in OUTCOMES}
    records = []
    indexes = {t: 0 for t in BANDS}
    for t, ear, f, b, *subjects in rows:
        indexes[t] += 1
        observations, excess = [], []
        for i, values in zip(LISTENERS, subjects, strict=True):
            check(all(isfinite(v) for v in values), 'nonfinite threshold')
            for name, ms, value in zip(OUTCOMES, ((f,), (b,), (f, b)), values, strict=True):
                sample = series[name][i]
                key = (t, ear, *ms)
                check(sample.setdefault(key, value) == value, f'inconsistent {name} {i} {key}')
            forward, backward, combined = values
            summed = 10 * log10(10 ** (forward / 10) + 10 ** (backward / 10))
            excess.append(combined - summed)
            observations.append(dict(listener=i, forward=forward, backward=backward, combined=combined,
                                     sumDbSL=summed, additionalDb=excess[-1]))
        records.append(dict(table=t, row=indexes[t], bandHz=BANDS[t], ear=ear, forwardMs=f, backwardMs=b,
                            observations=observations, meanAdditionalDb=fmean(excess),
                            rangeDb=[min(excess), max(excess)] if abs(excess[0]-excess[1]) > 2 else None))
    return series, records


def fit(training, held, outcome):
    check(held in LISTENERS and set(training) == set(LISTENERS) - {held}, 'listener split')
    sample, = training.values()
    estimates, coefficients = {}, []
    for table, ears in EARS.items():
        for ear in ears:
            if outcome == 'combined':
                for f in DURATIONS:
                    for b in DURATIONS:
                        estimates[table, ear, f, b] = sample[table, ear, f, b]
                continue
            short = sample[table, ear, 3]
            slope = (sample[table, ear, 300] - short) / log10(300 / 3)
            coefficients.append(dict(table=table, ear=ear, shortDbSL=short, dbPerDecade=slope))
            for ms in DURATIONS:
                estimates[table, ear, ms] = short + slope * log10(ms / 3)
    check(estimates.keys() == sample.keys(), 'training conditions')
    return estimates, fmean(sample.values()), coefficients


def evaluate(series, outcome):
    folds, errors, baseline = [], [], []
    for held in LISTENERS:
        training = {i: values for i, values in series.items() if i != held}
        estimates, constant, coefficients = fit(training, held, outcome)
        check(estimates.keys() == series[held].keys(), 'held conditions')
        predictions = []
        for key, predicted in estimates.items():
            observed = series[held][key]
            errors.append((predicted - observed) ** 2)
            baseline.append((constant - observed) ** 2)
            predictions.append(dict(table=key[0], ear=key[1], durationMs=key[2:],
                                    predictedDbSL=predicted, observedDbSL=observed))
        folds.append(dict(held=held, trainedOn=list(training), constantDbSL=constant,
                          coefficients=coefficients, predictions=predictions))
    return dict(observations=len(errors), rmseDb=sqrt(fmean(errors)), constantRmseDb=sqrt(fmean(baseline)), folds=folds)


def study(rows):
    series, records = thresholds(rows)
    return dict(doi='10.3758/BF03202870', experiment=4, page=402, signal='filtered click',
                masker='diotic broadband noise', silentGapMs=1, sampleRateHz=None, maskerLevelDbSPL=None,
                pureToneIntervalHz=None, thresholdUnit='dB SL', records=records,
                results={name: evaluate(series[name], name) for name in OUTCOMES})


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(ROWS)
    with args.output.open('x', encoding='utf-8') as target:
        json.dump(report, target, ensure_ascii=False, allow_nan=False, indent=2)
    for name, result in report['results'].items():
        print(name, {k: v for k, v in result.items() if k != 'folds'})
