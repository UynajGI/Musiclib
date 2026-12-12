"""从 Wu 等两项音流实验的个体条件汇总计算逐听者留出误差。"""
import argparse
from collections import defaultdict
import hashlib
from io import BytesIO
import json
from math import isclose, sqrt
from pathlib import Path
from statistics import fmean
import subprocess
from xml.etree import ElementTree
from zipfile import ZipFile


COMMIT = '9f168b1edbb6f86554d688c05ee198c294124db9'
FILE = 'Results of Experiments I & II.xlsx'
SHA256 = 'f333b1be0a39e5c683ba10e027385f52ee1498e7e3584e8a4c4b8d4b78cf6b86'
LISTENERS = 'EFGHIJKLMN'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def worksheet(repository):
    raw = subprocess.check_output(['git', '--git-dir=' + str(repository), 'cat-file', 'blob', f'{COMMIT}:{FILE}'])
    check(hashlib.sha256(raw).hexdigest() == SHA256, 'results workbook')
    with ZipFile(BytesIO(raw)) as book:
        strings = ElementTree.fromstring(book.read('xl/sharedStrings.xml'))
        names = [''.join(si.itertext()).strip() for si in strings.findall('{*}si')]
        sheet = ElementTree.fromstring(book.read('xl/worksheets/sheet1.xml'))
    values = {}
    for cell in sheet.iterfind('.//{*}c'):
        value = cell.findtext('{*}v')
        if not value:
            continue
        key = cell.attrib['r']
        check(key not in values, f'duplicate {key}')
        values[key] = names[int(value)] if cell.get('t') == 's' else value
    return values


def conditions(values, experiment):
    first = 4 if experiment == 1 else 74
    labels = ('average', 'effectiveave', 'miss') if experiment == 1 else ('5sec', '20sec', '40sec')
    trials = 15 if experiment == 1 else 5
    def text(column, row):
        return ''.join(values.get(f'{column}{row}', '').lower().split())
    for i, column in enumerate(LISTENERS, 1):
        check(text(column, first - 2) == f'subject{i}', f'{column}{first - 2} listener header')
    result, differences, excluded = {}, [], []
    for offset in range(60):
        row = first + offset
        ms, steps = 100 + 50 * (offset // 15), 4 + 4 * ((offset % 15) // 3)
        if offset % 15 == 0:
            check(text('A', row) == f'{ms}ms', f'A{row} duration {text("A", row)}')
        if offset % 3 == 0:
            check(text('B', row) == f'{steps}st', f'B{row} interval {text("B", row)}')
        if experiment == 2 and steps == 4:
            check(not any(text(c, row) for c in LISTENERS), f'unexpected 4st listeners {row}')
            excluded.append(row)
            continue
        check(text('C', row) == labels[offset % 3], f'C{row} label {text("C", row)}')
        people = [float(values[f'{c}{row}']) for c in LISTENERS]
        differences.append(abs(fmean(people) - float(values[f'D{row}'])))
        if experiment == 1 and offset % 3 != 2:
            continue
        check(all(x.is_integer() and 0 <= x <= trials for x in people), f'counts row {row}')
        seconds = None if experiment == 1 else (5, 20, 40)[offset % 3]
        result[ms, steps, seconds] = [int(x) for x in people]
    conflicts = sum(x > 1e-9 for x in differences)
    check(conflicts == (59 if experiment == 1 else 0), 'column D comparison')
    return result, dict(compared=len(differences), conflicts=conflicts, maxDifference=max(differences),
                        excludedRows=excluded, trials=trials)


def prediction(matrix, held, trials):
    training = [i for i in range(len(LISTENERS)) if i != held]
    groups = {'constant': (), 'onsetMs': (0,), 'semitones': (1,), 'condition': (0, 1, 2)}
    estimates = {}
    for name, axes in groups.items():
        totals = defaultdict(list)
        for key, counts in matrix.items():
            totals[tuple(key[i] for i in axes)].extend(counts[i] / trials for i in training)
        estimates[name] = {k: fmean(totals[tuple(k[i] for i in axes)]) for k in matrix}
    return estimates


def evaluate(matrix, meta):
    trials = meta['trials']
    errors = defaultdict(list)
    for held in range(len(LISTENERS)):
        estimates = prediction(matrix, held, trials)
        altered = {k: [v if i != held else (v + 1) % (trials + 1) for i, v in enumerate(values)]
                   for k, values in matrix.items()}
        check(prediction(altered, held, trials) == estimates, 'withheld observation in training')
        for name, predicted in estimates.items():
            errors[name].extend((predicted[k] - values[held] / trials) ** 2 for k, values in matrix.items())
    n = len(matrix) * len(LISTENERS)
    check(all(len(values) == n for values in errors.values()), 'prediction coverage')
    means = [dict(ms=k[0], semitones=k[1], distractionSeconds=k[2], count=sum(values),
                  trials=len(values) * trials, proportion=fmean(values) / trials) for k, values in matrix.items()]
    return dict(**meta, listeners=len(LISTENERS), observations=n, mean=fmean(r['proportion'] for r in means),
                rmse={k: sqrt(fmean(v)) for k, v in errors.items()}, conditions=means)


def study(repository):
    sheet = worksheet(repository)
    first, second = [evaluate(*conditions(sheet, experiment)) for experiment in (1, 2)]
    for result, n, baseline, conditioned in [(first, 200, 0.1846534588433853, 0.10438926832564632),
                                              (second, 480, 0.2134535412358342, 0.164679511669746)]:
        check(result['observations'] == n and isclose(result['rmse']['constant'], baseline)
              and isclose(result['rmse']['condition'], conditioned), f'listener errors {n}')
    totals = {s: sum(r['count'] for r in second['conditions'] if r['distractionSeconds'] == s)
              for s in (5, 20, 40)}
    check(totals == {5: 565, 20: 628, 40: 737}, 'distraction durations')
    return dict(commit=COMMIT, sha256=SHA256, missRate=first, integrationRate=second, integrations=totals)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('repository', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.repository)
    with args.output.open('x', encoding='utf-8') as target:
        json.dump(report, target, indent=2, allow_nan=False)
    for outcome in ('missRate', 'integrationRate'):
        print(outcome, {k: v for k, v in report[outcome].items() if k != 'conditions'})
