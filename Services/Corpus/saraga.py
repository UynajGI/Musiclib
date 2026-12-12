"""按 Saraga 原始标注把乐句映射到相邻 sama 之间的时间区间。"""
import argparse
import hashlib
import json
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from zipfile import ZipFile

import world
from world import require


REPO, COMMIT, FOLDER, JSON_DIGEST = world.SOURCES['saraga']
DIGEST = '557d1e8c9cdafa13f33a43c69513db2a0d19e1b12fd837e1187385def898137a'
SUFFIXES = dict(phrases='mphrases-manual.txt', sama='sama-manual.txt', tonic='ctonic.txt')
STATUSES = ('single', 'crossing', 'beforeFirst', 'fromLast', 'unmarked', 'pastLast')


def digest(files):
    value = hashlib.sha256()
    for path, raw in sorted(files.items()):
        value.update(path.encode() + b'\0' + hashlib.sha256(raw).digest())
    return value.hexdigest()


def recordings(files):
    documents = {k: v for k, v in files.items() if k.endswith('.json')}
    require(digest(documents) == JSON_DIGEST, 'Saraga metadata digest')
    require(digest(files) == DIGEST, 'Saraga annotation digest')
    return world.saraga(documents)


def read_archive(path):
    files = {}
    with ZipFile(path) as archive:
        for info in archive.infolist():
            _, _, name = info.filename.partition('/')
            if not name.startswith(FOLDER + '/') or not name.endswith(('.json', '.txt')):
                continue
            require(name not in files, f'duplicate entry {name}')
            files[name] = archive.read(info)
    return files


def lines(raw):
    return [(i, line.strip()) for i, line in enumerate(raw.decode('utf-8-sig').splitlines(), 1) if line.strip()]


def cycles(raw, path):
    marks = lines(raw)
    times = [Fraction(x) for _, x in marks]
    for i, (a, b) in enumerate(pairwise(times), 1):
        require(a <= b, f'{path} line {marks[i][0]} decreasing sama')
    return marks, times


def align(start, stop, marks, times):
    require(start < stop, 'empty phrase')
    first, last = bisect_right(times, start), bisect_left(times, stop)
    def coordinate(index, time):
        if index == 0 or index == len(times):
            return None
        left, right = times[index-1:index+1]
        require(left < right and left <= time <= right, 'sama coordinate')
        return dict(left=marks[index-1][0], right=marks[index][0], offset=str(time-left),
                    phase=str((time-left)/(right-left)))
    if not times:
        status = 'unmarked'
    elif start < times[0]:
        status = 'beforeFirst'
    elif start >= times[-1]:
        status = 'fromLast'
    elif stop > times[-1]:
        status = 'pastLast'
    else:
        status = 'crossing' if last > first else 'single'
    return dict(status=status, startCycle=coordinate(first, start), endCycle=coordinate(last, stop),
                crossed=[i for i, _ in marks[first:last]])


def phrase(line, text, path, marks, times):
    parts = text.split(maxsplit=3)
    require(len(parts) in (3, 4), f'{path} line {line} columns')
    onset, flag, duration = parts[:3]
    notes = parts[3] if len(parts) == 4 else None
    start = Fraction(onset)
    stop = start + Fraction(duration)
    meaning = {'1': 'recording', '2': 'ragaAndRecording'}.get(flag)
    return dict(line=line, onset=onset, duration=duration, end=str(stop), flag=flag, representative=meaning,
                notes=notes, cents=None, transcriber=None, **align(start, stop, marks, times))


def annotate(row, files):
    stem = row['path'][:-4]
    paths = {k: stem + ext if stem + ext in files else None for k, ext in SUFFIXES.items()}
    tonic = None
    if paths['tonic']:
        values = lines(files[paths['tonic']])
        require(len(values) == 1 and Fraction(values[0][1]) > 0, f'{stem} tonic')
        tonic = dict(line=values[0][0], hz=values[0][1])
    marks, times = cycles(files[paths['sama']], paths['sama']) if paths['sama'] else ([], [])
    phrases = None
    if paths['phrases']:
        phrases = [phrase(i, text, paths['phrases'], marks, times) for i, text in lines(files[paths['phrases']])]
        require(not phrases or tonic is not None, f'{stem} phrase without tonic')
    return dict(**row, annotations=paths, tonic=tonic, phrases=phrases,
                sama=[dict(line=i, seconds=x) for i, x in marks] if paths['sama'] else None)


def annotation_state(values):
    if values is None:
        return 'missing'
    return 'nonempty' if values else 'empty'


def summarize(rows):
    summary = world.tag_counts(rows)
    for tradition, info in summary.items():
        part = [r for r in rows if r['tradition'] == tradition]
        phrases = [p for r in part for p in r['phrases'] or []]
        files = {k: sum(r['annotations'][k] is not None for r in part) for k in SUFFIXES}
        counts = Counter(p['status'] for p in phrases)
        pairs = Counter('/'.join(annotation_state(r[k]) for k in ('phrases', 'sama')) for r in part)
        info.update(files=files, withBoth=sum(r['phrases'] is not None and r['sama'] is not None for r in part),
                    withBothNonempty=pairs['nonempty/nonempty'], phraseSamaFiles=pairs,
                    emptyPhraseFiles=sum(r['phrases'] == [] for r in part),
                    markers=sum(len(r['sama'] or []) for r in part), phrases=len(phrases),
                    flags=Counter(p['flag'] for p in phrases), missingNotes=sum(p['notes'] is None for p in phrases),
                    statuses={k: counts[k] for k in STATUSES})
    return summary


def verify(summary):
    expected = {'carnatic': (251, 117, 141, 197, 117, 98, 16882, 1474, (633, 520, 286, 30, 5, 0)),
                'hindustani': (108, 53, 75, 108, 53, 53, 11263, 3100, (1982, 462, 608, 46, 0, 2))}
    for name, values in expected.items():
        info = summary[name]
        actual = (info['recordings'], *(info['files'][k] for k in SUFFIXES), info['withBoth'],
                  info['withBothNonempty'], info['markers'], info['phrases'], tuple(info['statuses'][k] for k in STATUSES))
        require(actual == values, f'{name} totals {actual}')
    require(sum(x['missingNotes'] for x in summary.values()) == 3, 'missing note strings')
    for flag, count in [('0.5', 8), ('1.05', 1)]:
        require(sum(x['flags'].get(flag, 0) for x in summary.values()) == count, f'flag {flag}')


def study(files):
    rows = [annotate(row, files) for row in recordings(files)]
    found = {path for row in rows for path in row['annotations'].values() if path}
    require(found == {p for p in files if p.endswith(tuple('.' + s for s in SUFFIXES.values()))},
            'orphan annotation files')
    summary = summarize(rows)
    verify(summary)
    return rows, dict(repo=REPO, commit=COMMIT, sha256=DIGEST, metadataSha256=JSON_DIGEST, traditions=summary)


def export(output, rows, summary):
    output.mkdir()
    world.json_file(output / 'summary.json', summary)
    with (output / 'recordings.jsonl').open('x', encoding='utf-8', newline='\n') as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=False) + '\n')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    rows, summary = study(read_archive(args.archive))
    export(args.output, rows, summary)
    print(json.dumps(summary['traditions']))
