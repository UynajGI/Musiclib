"""按原小节、拍位和独立和声文本核对众赞歌的乐句标记。"""
import argparse
import hashlib
import json
import re
import sqlite3
from collections import Counter, defaultdict
from contextlib import closing
from fractions import Fraction
from pathlib import Path
from zipfile import ZipFile

from audit_report import check
from import_chorales import SHA256, catalog, fermata_starts, project_score, read_source


COMMIT = '1c61fe41b8c2910296d7d2bcbf6476c7c1f2fe35'
PREFIX = f'When-in-Rome-{COMMIT}/Corpus/Early_Choral/Bach,_Johann_Sebastian/Chorales/'
ANALYSES = '06f8a90fde0c3b88ea46b2e41852fdfae53909b2dcb137190540aad73805fe9f'
METADATA = '6821cc3967ed5b320b5c9cba9740282e9f7989326be8e608bbbcaf29ff88f596'
INCLUDED = 'a42af755ed9afb872cb6041b1ac92bde43ce94d9e88e2989a3ebcf6db436076f'
REPEATS = (':||', '||:', ':||:')


def checked_files(archive, paths, digest):
    records = [archive.read(path) for path in paths]
    check(hashlib.sha256(b''.join(records)).hexdigest() == digest, f'analysis version {paths[0]}')
    return [data.decode('utf-8-sig') for data in records]


def documents(wheel, source):
    if source is None:
        paths = [f'music21/corpus/bach/choraleAnalyses/riemenschneider{n:03}.rntxt' for n in range(1, 21)]
        sections = checked_files(wheel, paths, INCLUDED)
        return [(path, text, None) for path, text in zip(paths, sections, strict=True)]
    with ZipFile(source) as archive:
        folders = [f'{PREFIX}{n:03}/' for n in range(1, 372)]
        paths = [folder + 'analysis.txt' for folder in folders]
        sections = checked_files(archive, paths, ANALYSES)
        meta = checked_files(archive, [folder + 'remote.json' for folder in folders], METADATA)
        return [(path, text, json.loads(data)) for path, text, data in zip(paths, sections, meta, strict=True)]


def tokens(text):
    fields, labels, repeats = {}, [], []
    key = None
    for line, raw in enumerate(text.splitlines(), 1):
        parts = raw.split()
        if not parts:
            continue
        first = parts[0]
        for field in ('Analyst', 'Proofreader', 'BWV', 'Title'):
            if first == field + ':':
                fields.setdefault(field, []).append(dict(line=line, value=raw.split(':', 1)[1].strip()))
        main = re.fullmatch(r'm(\d+[a-z]?)', first)
        alternate = re.fullmatch(r'm(\d+[a-z]?)var(\d+)', first)
        measure = (main or alternate)[1] if main or alternate else None
        local, harmony, beat = key, None, Fraction(1)
        for i, term in enumerate(parts):
            if term in REPEATS:
                repeats.append(dict(line=line, token=i, symbol=term))
            elif term == '||':
                nxt = parts[i + 1] if i + 1 < len(parts) else None
                labels.append(dict(line=line, token=i, header=first, measure=measure, beat=str(beat),
                                   variant=alternate[2] if alternate else None, localKey=local,
                                   harmony=harmony, following=nxt, sameBeatKey=bool(nxt and nxt.endswith(':')),
                                   cadence=None))
            elif re.fullmatch(r'b\d+(?:\.\d+)?', term):
                beat = Fraction(term[1:])
            elif re.fullmatch(r'[A-Ga-g][#b-]*:', term):
                local = term[:-1]
            elif i:
                harmony = term
        if main:
            key = local
    return fields, labels, repeats


def locate(label, bars, same_file, frames, fermatas):
    if label['variant']:
        return 'variant'
    if not label['measure']:
        return 'outsideMeasure'
    if label['sameBeatKey']:
        return 'sameBeatKey'
    if not same_file:
        return 'fileConflict'
    indices = bars.get(label['measure'], [])
    if not indices:
        return 'missingMeasure'
    if len(indices) > 1:
        return 'ambiguousMeasure'
    index, measure = indices[0]
    label.update(measureIndex=index, meter=measure['meter'])
    if measure['meter'][1] != 4:
        return 'otherBeatUnit'
    t = Fraction(*measure['start']) + Fraction(label['beat']) - 1
    label.update(time=str(t), fermata=t in fermatas)
    if t not in frames:
        return 'missingFrame'
    return 'located'


def annotations(document, number, member, mapping, starts, fermatas):
    _, text, info = document
    fields, labels, repeats = tokens(text)
    if info is not None:
        check(info['Riemenschneider'] == number, f'remote number R{number}')
    same = info is None or member.rsplit('/', 1)[1] in (info.get('music21') or [])
    bars = defaultdict(list)
    for index, bar in enumerate(mapping['measures']):
        bars[bar['number']].append((index, bar))
    for label in labels:
        label['status'] = locate(label, bars, same, starts, fermatas)
    return fields, labels, repeats, same


def compare(wheel, row, db, document):
    path, _, info = document
    number = row['number']
    root, source = read_source(wheel, row)
    member = source['member']
    check(db.execute('SELECT member FROM catalog WHERE number=?', (number,)).fetchone() == (member,),
          f'catalog R{number}')
    _, mapping = project_score(root)
    fermatas = set(fermata_starts(root, mapping, 0))
    frames = {Fraction(t): (bool(candidate), json.loads(data)) for t, candidate, data in db.execute(
        'SELECT beat,candidate,data FROM frame WHERE member=?', (member,))}
    starts = {Fraction(*e['start']) for voice in mapping['voices'] for e in voice['events']}
    check(starts == frames.keys(), f'frame coverage R{number}')
    fields, labels, repeats, same = annotations(document, number, member, mapping, starts, fermatas)
    for label in labels:
        if label['status'] != 'located':
            continue
        candidate, frame = frames[Fraction(label['time'])]
        label.update(candidate=candidate, bassMotion=frame['bassMotion'], sopranoMotion=frame['sopranoMotion'],
                     chords=frame['chords'], previousChords=frame['previousChords'])
    located = {Fraction(mark['time']) for mark in labels if mark['status'] == 'located'}
    bins = Counter()
    for t, (candidate, _) in frames.items():
        bins['marked' if t in located else 'remaining', candidate] += 1
    counts = {group: [bins[group, True], bins[group, False]] for group in ('marked', 'remaining')}
    return dict(number=number, member=member, bwv=row['bwv'], part=mapping['voices'][0]['partId'],
                path=path, fields=fields, remoteBwv=info.get('BWV') if info else None,
                remoteFiles=info.get('music21') if info else None, fileConflict=not same,
                labels=labels, repeats=repeats, frames=len(frames), counts=counts,
                extraFermatas=list(map(str, sorted(fermatas - located))),
                unmarkedCandidates=list(map(str, sorted(t for t, v in frames.items() if v[0] and t not in located))))


def summary(pieces):
    status, repeats, analysts = Counter(), Counter(), Counter()
    by_source = defaultdict(list)
    matched = []
    for piece in pieces:
        analysts.update(item['value'] for item in piece['fields'].get('Analyst', []))
        repeats.update(r['symbol'] for r in piece['repeats'])
        for mark in piece['labels']:
            status[mark['status']] += 1
            if mark['status'] != 'located':
                continue
            by_source[piece['member'], mark['time']].append((piece['number'], mark))
            matched.append(mark)
    differing = [dict(member=member, time=t, numbers=[n for n, _ in records])
                 for (member, t), records in by_source.items()
                 if len({(m['localKey'], m['harmony']) for _, m in records}) > 1]
    at_source = [records[0][1] for records in by_source.values()]
    conflicts = [p['number'] for p in pieces if p['fileConflict']]
    return dict(documents=len(pieces), marks=sum(status.values()), statuses=status, repeats=repeats,
                fileConflicts=conflicts, analysts=analysts, candidates=sum(m['candidate'] for m in matched),
                withFermata=sum(m['fermata'] for m in matched), sourceTimes=len(by_source),
                sourceCandidates=sum(m['candidate'] for m in at_source), differingReadings=differing,
                cadenceReviews=None)


def controls(pieces, stats, external):
    if external:
        expected = dict(variant=52, outsideMeasure=2, sameBeatKey=20, fileConflict=7, missingMeasure=12,
                        ambiguousMeasure=7, otherBeatUnit=9, missingFrame=9, located=1912)
        check(stats['fileConflicts'] == [46, 248], f"remote files {stats['fileConflicts']}")
        check(stats['repeats'] == {':||': 196, '||:': 8, ':||:': 1}, f"repeats {stats['repeats']}")
        check(stats['statuses'] == expected and stats['candidates'] == 576, f'Rome {stats}')
        closing = [m for m in pieces[277]['labels'] if m.get('time') == '55']
        check(len(closing) == 1 and closing[0]['fermata'] and closing[0]['localKey'] == 'E' and
              closing[0]['harmony'] == 'I', f'R278 closing {closing}')
        return
    check(stats['statuses'] == dict(variant=3, sameBeatKey=6, ambiguousMeasure=1, located=94) and
          stats['candidates'] == 33 and stats['repeats'] == {':||': 8}, f'music21 {stats}')
    check(stats['analysts'] == {'Andrew Jones': 6, 'Dmitri Tymoczko': 14}, f"authors {stats['analysts']}")
    retained = [piece for piece in pieces if piece['number'] != 11]
    counts = {k: [sum(p['counts'][k][i] for p in retained) for i in (0, 1)] for k in ('marked', 'remaining')}
    check(counts == {'marked': [32, 54], 'remaining': [24, 1436]}, f'19 scores {counts}')
    check(all(m['fermata'] for p in retained for m in p['labels'] if m['status'] == 'located'), 'fermata')
    stats.update(excludingR011=counts)


def study(path, database, archive):
    with path.open('rb') as stream:
        check(hashlib.file_digest(stream, 'sha256').hexdigest() == SHA256, 'music21 wheel')
    with ZipFile(path) as wheel, closing(sqlite3.connect(database.resolve().as_uri() + '?mode=ro', uri=True)) as db:
        db.execute('PRAGMA trusted_schema=OFF')
        docs = documents(wheel, archive)
        rows = catalog(wheel)[:len(docs)]
        pieces = [compare(wheel, row, db, document) for row, document in zip(rows, docs, strict=True)]
    stats = summary(pieces)
    controls(pieces, stats, archive is not None)
    return dict(source=COMMIT if archive else SHA256, summary=stats, pieces=pieces)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('wheel', type=Path)
    cli.add_argument('database', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--rome', type=Path)
    args = cli.parse_args()
    report = study(args.wheel, args.database, args.rome)
    with args.output.open('x', encoding='utf-8') as stream:
        json.dump(report, stream, indent=2, ensure_ascii=False)
    print(json.dumps(report['summary'], ensure_ascii=False))
