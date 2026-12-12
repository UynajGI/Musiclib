"""在 GuitarSet 的逐弦转写上逐段核对谱面标签、演奏标签和每次发声音集。"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import pairwise
import json
from pathlib import Path
import re
from zipfile import ZipFile

from audit_report import check
from details import NATURAL


SHA256 = '8daa02e6417ccca1685feb44b135e95928ad7037e5032ecb326b5791856fda99'
QUALITIES = {
    '': '', 'maj': '1 3 5', 'min': '1 b3 5', '7': '1 3 5 b7', 'hdim7': '1 b3 b5 b7',
    'maj7': '1 3 5 7', 'min7': '1 b3 5 b7', 'maj6': '1 3 5 6', 'min6': '1 b3 5 6',
    '9': '1 3 5 b7 9', 'min9': '1 b3 5 b7 9', 'maj9': '1 3 5 7 9', 'sus2': '1 2 5',
    'sus4': '1 4 5', 'aug': '1 3 #5', '11': '1 3 5 b7 9 11', 'dim7': '1 b3 b5 bb7',
    'minmaj7': '1 b3 5 7', 'min11': '1 b3 5 b7 9 11'}


def degree(text):
    m = re.fullmatch(r'([b#]*)([1-9]|1[0-3])', text)
    check(m, f'degree {text}')
    step = (int(m[2]) - 1) % 7
    return (NATURAL['CDEFGAB'[step]] + m[1].count('#') - m[1].count('b')) % 12


def chord(label):
    m = re.fullmatch(r'([A-G])([b#]?):(\w*)(?:\(([^)]+)\))?(?:/([b#]*\d+))?', label)
    check(m and m[3] in QUALITIES, f'chord {label}')
    root = (NATURAL[m[1]] + {'b': -1, '#': 1, '': 0}[m[2]]) % 12
    members = set(QUALITIES[m[3]].split())
    for item in m[4].split(',') if m[4] else []:
        if item.startswith('*'):
            members.discard(item[1:])
        else:
            members.add(item)
    check(members, label)
    return root, {degree(d) for d in members}, m[5]


def interval(row):
    return row['time'], row['time'] + row['duration']


def labels(sheet, performance):
    check(interval(sheet) == interval(performance), 'chord boundaries')
    root, expected, _ = chord(sheet['value'])
    annotated, played, bass = chord(performance['value'])
    check(root == annotated and bass, 'shared root and notated bass')
    return root, expected, played, degree(bass)


def inversion(offset, tones):
    if offset not in tones:
        return 'outside'
    if offset == 0:
        return 'root'
    return {3: 'first', 4: 'first', 6: 'second', 7: 'second', 10: 'third'}.get(offset, 'other')


def segment(sheet, performance, notes, stats):
    root, expected, played, bass = labels(sheet, performance)
    start, stop = interval(sheet)
    selected, boundaries = [], {start, stop}
    for note in notes:
        left, right = max(start, note['start']), min(stop, note['stop'])
        if left >= right:
            continue
        boundaries.update((left, right))
        d = (note['midi'] - root) % 12
        attack = note['start'] >= start
        selected.append(dict(**note, degree=d, attack=attack, sheet=d in expected, performance=d in played))
        stats.update(overlaps=1, attacks=int(attack), sheetMember=int(attack and d in expected),
                     performedMember=int(attack and d in played), sustained=int(not attack))
    pitches = {r['degree'] for r in selected}
    missing, extra = expected - pitches, pitches - expected
    stats.update(segments=1, omitted=int(bool(missing)), extra=int(bool(extra)),
                 relabelled=int(expected != played), annotationMatch=int(pitches == played))
    slices = []
    for a, b in pairwise(sorted(boundaries)):
        active = [r for r in selected if r['start'] <= a < r['stop']]
        if not active:
            stats['silent'] += 1
            slices.append(dict(start=a, stop=b, events=[], bass=None))
            continue
        actual = min(r['midi'] for r in active)
        low = (actual - root) % 12
        present = {r['degree'] for r in active}
        kind = inversion(low, expected)
        stats.update(sounding=1, bassMatch=int(low == bass))
        stats['bass/' + kind] += 1
        slices.append(dict(start=a, stop=b, events=[r['id'] for r in active], bass=actual,
                           inversionAgainstSheet=kind, bassMatch=low == bass,
                           missing=sorted(expected - present), extra=sorted(present - expected)))
    return dict(start=start, stop=stop, sheet=sheet['value'], performance=performance['value'],
                root=root, slashBass=(root + bass) % 12, omitted=sorted(missing), extra=sorted(extra),
                removedInAnnotation=sorted(expected - played), addedInAnnotation=sorted(played - expected),
                events=selected, slices=slices)


def recording(name, source, stats):
    annotations = source['annotations']
    lines = [a for a in annotations if a['namespace'] == 'note_midi']
    sheet, performance = [a for a in annotations if a['namespace'] == 'chord']
    check([a['annotation_metadata']['data_source'] for a in lines] == list('012345'), name)
    check(performance['annotation_metadata']['data_source'] ==
          'Semi-automatic chord transcription with manual verification', name)
    notes = []
    for string, line in enumerate(lines):
        stats[f'string/{string}'] += len(line['data'])
        for i, row in enumerate(line['data']):
            a, b = interval(row)
            check(a < b and 0 <= row['value'] <= 127, f'{name} {string} {i}')
            notes.append(dict(id=[string, i], start=a, stop=b, value=row['value'], midi=round(row['value'])))
    jazz = bool(re.search('_Jazz[123]-', name))
    stats.update(files=1, notes=len(notes), jazzNotes=len(notes) if jazz else 0)
    segments = [segment(s, p, notes, stats) for s, p in zip(sheet['data'], performance['data'], strict=True)]
    attacks = Counter(tuple(r['id']) for s in segments for r in s['events'] if r['attack'])
    check(attacks == Counter(tuple(r['id']) for r in notes), f'{name} attack coverage')
    return dict(file=name, jazz=jazz, segments=segments)


def controls(data):
    sheet, performance = [a['data'][0] for a in data['annotations'] if a['namespace'] == 'chord']
    check(labels(sheet, performance) == (3, {0, 4, 7}, {0, 2, 7, 11}, 0), 'first voicing')
    for modified in [{**performance, 'time': 1}, {**performance, 'value': 'D:maj/1'}]:
        try:
            labels(sheet, modified)
        except ValueError:
            continue
        raise ValueError('accepted changed chord time or root')
    check(chord('B:maj6(b5,*5)/1')[1] == {0, 4, 6, 9}, 'altered fifth')
    check(chord('D#:(1,5,b9,b7)/5')[1] == {0, 7, 1, 10}, 'explicit set')


def audit(path, output):
    with path.open('rb') as file:
        check(hashlib.file_digest(file, 'sha256').hexdigest() == SHA256, 'GuitarSet digest')
    total, jazz = Counter(), Counter()
    with ZipFile(path) as archive, output.open('x', encoding='utf-8') as out:
        for name in sorted(n for n in archive.namelist() if n.endswith('_comp.jams')):
            source = json.loads(archive.read(name), parse_float=Fraction)
            if name.endswith('00_BN1-129-Eb_comp.jams'):
                controls(source)
            counts = Counter()
            result = recording(name, source, counts)
            total.update(counts)
            if result['jazz']:
                jazz.update(counts)
            out.write(json.dumps(result, default=str, separators=(',', ':')) + '\n')
    check([total[f'string/{i}'] for i in range(6)] == [4344, 7840, 10547, 10092, 8753, 4039], 'strings')
    keys = ['files', 'segments', 'notes', 'attacks', 'jazzNotes', 'sheetMember', 'overlaps', 'sustained',
            'omitted', 'extra']
    check([total[k] for k in keys] == [180, 2160, 45615, 45615, 6510, 37179, 48351, 2736, 565, 1793],
          f'GuitarSet coverage {total}')
    return dict(total=total, jazz=jazz)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    print(json.dumps(audit(args.archive, args.output)))
