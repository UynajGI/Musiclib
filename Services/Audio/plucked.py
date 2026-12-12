"""用实测分音核对吉他与竖琴的发声组、方向预测和同音多条记录。"""
import argparse
import hashlib
import json
from math import isfinite
from pathlib import Path
from statistics import fmean
from zipfile import ZipFile

import numpy as np

from tones import FEATURES, PREFIX, TONES, check, feature_rows, midi, radiation


GUITAR = 'Acoustic guitar modern'
HARP = 'Double action harp modern'
PITCHES = {GUITAR: set(range(40, 84)), HARP: set(range(23, 103)) - {24, 26}}
DOUBLES = {'a2', 'b3', 'd3', 'e2', 'e4', 'g3'}


def recordings(path):
    data = {name: {'pp': {}, 'ff': {}} for name in PITCHES}
    files = set()
    for line, row in feature_rows(path):
        if row['Group'] != 'Plucked':
            continue
        name, level, tone = row['Label'], row['Dynamic'], row['Pitch']
        check(name in data and level in data[name] and midi(tone) in PITCHES[name], f'identity {line}')
        check(row['FILE'] not in files and f'_{level}_' in row['FILE'] and row['FILE'].endswith('_'+tone),
              f'feature filename {line}')
        files.add(row['FILE'])
        power = float(row['SoundPower in dB'])
        check(isfinite(power), f'power {line}')
        check({'TEE_Att', 'TEE_Dec', 'TEE_Rel', 'TEE_EffDur'} <= row.keys(), f'envelope columns {line}')
        data[name][level].setdefault(tone, []).append(dict(line=line, powerDb=power, fields=row))
    check(len(files) == 256, 'Plucked coverage')
    for name, levels in data.items():
        for level, groups in levels.items():
            repeated = {tone for tone, rows in groups.items() if len(rows) > 1}
            check(repeated == (DOUBLES if name == GUITAR else set()), f'{name} {level} duplicates')
            check(set(map(midi, groups)) == PITCHES[name] and len(groups) == len(PITCHES[name]) and
                  all(len(rows) in (1, 2) for rows in groups.values()), f'{name} {level} inventory')
    return data


def instrument(archive, name, levels):
    stem = name.replace(' ', '_')
    folder = PREFIX + stem + '/'
    members = {k: f'{folder}{stem}_{k}_singleTones.sofa' for k in levels['ff']}
    files = [n for n in archive.namelist() if n.startswith(folder) and n.endswith('.sofa')]
    check(sorted(members.values()) == sorted(files), f'{name} SOFA inventory')
    notes, residuals, grid = {}, [], None
    for tone in sorted(members, key=midi):
        entry, positions = radiation(archive, members[tone], tone)
        if grid is None:
            grid = positions
        check(np.array_equal(positions, grid), f'{name} grid')
        candidates = [dict(line=r['line'], file=r['fields']['FILE'], powerDb=r['powerDb'],
                           residualDb=entry['estimateDb']-r['powerDb']) for r in levels['ff'][tone]]
        unique = len(candidates) == 1
        if unique:
            residuals.append(candidates[0]['residualDb'])
        notes[tone] = dict(**entry, candidates=candidates, unique=unique,
                           uniqueResidualDb=candidates[0]['residualDb'] if unique else None,
                           frequencyRangeHz=[entry['frequenciesHz'][0], entry['frequenciesHz'][-1]],
                           bandwidthHz=None, techniqueEvidence=[])
    errors = np.asarray([r['errorsDb'] for r in notes.values()])
    summary = dict(notes=len(notes), unique=len(residuals), ambiguous=len(notes)-len(residuals),
                   biasDb=fmean(residuals), maeDb=fmean(map(abs, residuals)),
                   partialColumns=sum(r['bands'] for r in notes.values()), missingCells=32*len(notes),
                   directionMaeDb=np.mean(np.abs(errors), axis=(0, 1)).tolist())
    target = 4.4475 if name == GUITAR else 3.4035
    check(abs(summary['biasDb']-target) < 0.0001, f'{name} bias {summary}')
    return dict(positions=grid.tolist(), positionUnits=['degree', 'degree', 'metre'], pressureUnit='Pa',
                frequencyUnit='Hz', features=levels, notes=notes, summary=summary)


def evidence_template(instruments):
    return [dict(instrument=name, tone=tone, midi=row['midi'], dynamic='ff', member=row['member'],
                 tonesSha256=TONES, source=None, sourceSha256=None, line=None, technique=None, signer=None)
            for name, data in instruments.items() for tone, row in data['notes'].items()]


def attach(instruments, path):
    records = json.loads(path.read_text(encoding='utf-8'))
    targets = {t['member']: t for t in evidence_template(instruments)}
    seen = set()
    for record in records:
        member = record['member']
        check(member in targets and set(record) == set(targets[member]), 'evidence fields')
        for key, value in targets[member].items():
            if value is not None:
                check(record[key] == value, f'evidence {key}')
        source = record['source']
        check(isinstance(source, str) and source.strip(), 'evidence source')
        raw = (path.parent / source).read_bytes()
        check(hashlib.sha256(raw).hexdigest() == record['sourceSha256'], 'evidence digest')
        lines = raw.decode('utf-8-sig').splitlines()
        line = record['line']
        check(type(line) is int and 1 <= line <= len(lines), 'evidence line')
        text = lines[line-1]
        technique, signer = record['technique'], record['signer']
        check(member in text, 'measurement identity')
        check(isinstance(technique, str) and technique.strip().casefold() not in ('', 'et', 'st', 'plucked')
              and technique in text.replace(member, ''), 'technique text')
        check(signer is None or isinstance(signer, str) and signer.strip() and signer in text, 'evidence signer')
        key = (member, record['sourceSha256'], line)
        check(key not in seen, 'duplicate evidence')
        seen.add(key)
        note = instruments[record['instrument']]['notes'][record['tone']]
        note['techniqueEvidence'].append(record)
        techniques = {r['technique'] for r in note['techniqueEvidence']}
        note['technique'] = technique if len(techniques) == 1 else None


def study(features, tones, evidence):
    data = recordings(features)
    with tones.open('rb') as stream:
        check(hashlib.file_digest(stream, 'sha256').hexdigest() == TONES, 'SOFA digest')
    with ZipFile(tones) as archive:
        instruments = {name: instrument(archive, name, levels) for name, levels in data.items()}
    if evidence is not None:
        attach(instruments, evidence)
    return dict(featuresSha256=FEATURES, tonesSha256=TONES, instruments=instruments)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('features', type=Path)
    cli.add_argument('tones', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--template', type=Path)
    cli.add_argument('--evidence', type=Path)
    args = cli.parse_args()
    report = study(args.features, args.tones, args.evidence)
    with args.output.open('x', encoding='utf-8') as target:
        json.dump(report, target, allow_nan=False, indent=2)
    if args.template:
        with args.template.open('x', encoding='utf-8') as target:
            json.dump(evidence_template(report['instruments']), target, indent=2)
    for label, data in report['instruments'].items():
        print(label, data['summary'])
