"""核对 GQ39 的曲目表、琴谱版本与 39 段演奏标注。"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from xml.etree import ElementTree
from zipfile import ZipFile


COMMIT = 'f5370f70073f501fc29f87490f30f81e8408fee9'
ARCHIVE = 'c04ff7f60d0a67e9124c9631b6f75bc4888cc58cbfa1b446e3ff7997dbfbe0c6'
BOOKS = '6c175cb395328d38be343db76192c41f507df55d85071d40661fa894774ea3ad'
PIECES = ('ciou', 'feng', 'gu', 'guan', 'jiou', 'liang', 'siang', 'yang', 'yi', 'yu')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def worksheet(book, number, strings):
    source = ElementTree.fromstring(book.read(f'xl/worksheets/sheet{number}.xml'))
    rows = {}
    for row in source.findall('.//{*}row'):
        index = int(row.attrib['r'])
        cells = {}
        for cell in row.findall('{*}c'):
            value = cell.findtext('{*}v')
            if value is None:
                continue
            col = re.fullmatch(r'([A-Z]+)' + str(index), cell.attrib['r'])[1]
            check(col not in cells, f'duplicate cell {col}{index}')
            cells[col] = strings[int(value)] if cell.get('t') == 's' else value
        if cells:
            check(index not in rows, f'duplicate row {index}')
            rows[index] = cells
    return rows


def workbook(data, sheets):
    with ZipFile(BytesIO(data)) as book:
        strings = []
        if 'xl/sharedStrings.xml' in book.namelist():
            strings = [''.join(s.itertext()) for s in ElementTree.fromstring(book.read('xl/sharedStrings.xml'))]
        return {n: worksheet(book, n, strings) for n in sheets}


def originals(raw):
    check(sha256(raw).hexdigest() == ARCHIVE, 'GQ39 archive digest')
    books, digest = {}, sha256()
    with ZipFile(BytesIO(raw)) as z:
        check(z.comment == COMMIT.encode(), 'GQ39 commit')
        for member in sorted(z.namelist()):
            if not member.endswith('.xlsx'):
                continue
            name = member.split('/', 1)[1]
            check(name not in books, f'duplicate workbook {name}')
            books[name] = z.read(member)
            digest.update(name.encode() + b'\0' + books[name])
        readme = z.read(next(m for m in z.namelist() if m.endswith('/README.md'))).decode()
    check(len(books) == 72 and digest.hexdigest() == BOOKS, 'GQ39 workbook digest')
    return books, readme


def catalogue(readme, scores, clips):
    lines = [(n, [c.strip() for c in line.strip(' |').split('|')])
             for n, line in enumerate(readme.splitlines(), 1) if line.startswith('| ')]
    records = [(n, fields) for n, fields in lines if fields[0] != 'Total' and fields[2].isdigit()]
    sections = {name.split('_')[0] for name in scores}
    pieces = {}
    for key, (line, fields) in zip(PIECES, records, strict=True):
        title, artist, written, performed, cd, track = fields
        sources = sorted(s for s in sections if s[:-2] == key)
        takes = sorted(n for n in clips if n[:-2] == key)
        check((len(sources), len(takes)) == (int(written), int(performed)), f'README counts {key}')
        pieces[key] = dict(line=line, title=title, artist=artist, cd=cd, track=track, sections=sources, clips=takes)
    check(len(sections) == 31 and len(clips) == 39, 'section and clip counts')
    return pieces


def notes(name, number, sheet):
    columns = 'ABCDEFGHIJKLMN' if number == 1 else 'ABCDEFGHIJK'
    rows = [dict(row=i, cells={c: data.get(c) for c in columns})
            for i, data in sorted(sheet.items()) if i > 1 and 'E' in data]
    result = dict(file=name, sheet=number, header=sheet[1], notes=rows)
    if number == 1:
        header = sheet[1].get('N', '').lower()
        result['section'] = sheet[2].get('B')
        result['columnN'] = None
        if 'timbre' in header:
            result['columnN'] = 'timbre'
        elif 'perf' in header and 'pitch' in header:
            result['columnN'] = 'performancePitch'
        return result
    header = sheet[1].get('K', '').lower()
    result['columnK'] = None
    if 'contour' in header:
        result['columnK'] = 'contour'
    elif 'duration' in header or 'duraion' in header:
        result['columnK'] = 'duration'
    return result


def differences(left, right, columns):
    if len(left) != len(right):
        return None
    result = []
    for a, b in zip(left, right, strict=True):
        changed = [c for c in columns if a['cells'][c] != b['cells'][c]]
        if changed:
            result.append(dict(left=a['row'], right=b['row'], columns=changed))
    return result


def compare_sources(clip, written, scores):
    target = written['notes']
    candidates = {}
    for name, source in scores.items():
        if name.split('_')[0][:-2] != clip[:-2] or source['section'] != written['section']:
            continue
        diff = differences(source['notes'], target, 'EF')
        if diff is not None:
            candidates[name] = diff
    if candidates:
        return dict(singleEF=candidates, joined=None)
    check(clip == 'yu06', f'no score candidate {clip}')
    parts, start = [], 0
    for name in ('yu03', 'yu04'):
        rows = scores[name]['notes']
        stop = start + len(rows)
        segment = target[start:stop]
        check(differences(rows, segment, 'EFGHIJKLM') == [], f'{clip} / {name} E–M')
        parts.append(dict(score=name, scoreRows=[r['row'] for r in rows], clipRows=[r['row'] for r in segment]))
        start = stop
    check(start == len(target), 'yu06 coverage')
    return dict(singleEF={}, joined=dict(columns='EFGHIJKLM', parts=parts))


def study(archive):
    books, readme = originals(archive.read_bytes())
    meta = workbook(books['0_piecelist.xlsx'], (1, 2))
    index = {data['A']: dict(row=i, cells={c: data.get(c) for c in 'ABCDEFG'})
             for i, data in meta[1].items() if i > 1}
    check(len(index) == len(meta[1]) - 1 == 39, 'duplicate or missing clip')
    musicians = [dict(row=i, text=meta[2][i]['A']) for i in range(1, 11)]
    scores = {Path(name).stem: notes(name, 1, workbook(data, (1,))[1])
              for name, data in books.items() if name.startswith('score_annotation/')}
    pieces = catalogue(readme, scores, index)
    clips = {}
    for clip, record in index.items():
        name = f'performance_annotation/{clip}_p.xlsx'
        sheets = workbook(books[name], (1, 2))
        written, played = [notes(name, n, sheets[n]) for n in (1, 2)]
        check(len(played['notes']) == int(record['cells']['F']), f'n_note {clip}')
        clips[clip] = dict(metadata=record, written=written, played=played,
                           sources=compare_sources(clip, written, scores),
                           differencesEFG=differences(written['notes'], played['notes'], 'EFG'))
    total = dict(scoreRows=sum(len(s['notes']) for s in scores.values()),
                 writtenRows=sum(len(c['written']['notes']) for c in clips.values()),
                 playedRows=sum(len(c['played']['notes']) for c in clips.values()),
                 sameLength=sum(c['differencesEFG'] is not None for c in clips.values()),
                 sameEFG=sorted(n for n, c in clips.items() if c['differencesEFG'] == []))
    return dict(commit=COMMIT, archiveSHA256=ARCHIVE, xlsxSHA256=BOOKS, audio=None, pieces=pieces,
                metadataHeader=meta[1][1], musicians=musicians, scores=scores, clips=clips, totals=total)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('archive', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.archive)
    with args.output.open('x', encoding='utf-8') as target:
        json.dump(report, target, ensure_ascii=False, indent=2, allow_nan=False)
    print(report['totals'])
