"""按卷定位《御定曲谱》全文的句韵、题签、异名及待校字符。"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

import qupu_index
from world import SOURCES, json_file, qupu, require, source


NORTH = [338, 462, 594, 698, 736, 952, 1106, 1212, 1716, 1888, 1968, 2002]
MODE = re.compile(r'^(.{1,5})【[^】]*其音[^】]*】$')
SOUTH = re.compile(r'^(.{0,6}?)(引子|过曲|尾声总论)$')
INLINE = re.compile(r'(?<=】)([^【】]{0,6}?(?:引子|过曲|尾声总论))$')
ALIAS = ('又名', '一名', '即')


def digest(text):
    return hashlib.sha256(text.encode('utf-8')).hexdigest()


def heading(number, volume, raw):
    value = raw.strip()
    if 1 <= volume <= 4 and (mode := MODE.fullmatch(value)):
        return dict(line=number, column=raw.index(value)+1, label=value, mode=mode[1], kind='北曲宫调')
    if volume >= 5 and (match := SOUTH.fullmatch(value)):
        return dict(line=number, column=raw.index(value)+1, label=value, mode=match[1] or None, kind=match[2])
    return None


def location(number, raw):
    marks, segments, start = [], [], 0
    for m in qupu_index.MARK.finditer(raw):
        label = m[1]
        kind = label[0] if label.startswith(('韵', '句')) else '注'
        marks.append(dict(column=m.start()+1, end=m.end(), literal=m[0], kind=kind,
                          alias=label.startswith(ALIAS), incipit=label.startswith(('此系引子', '此亦引子'))))
        if kind in ('韵', '句'):
            segments.append(dict(column=start+1, end=m.end(), markColumn=m.start()+1, kind=kind))
            start = m.end()
    require(len(marks) == raw.count('【') == raw.count('】'), f'unpaired brackets at {number}')
    bare = qupu_index.MARK.sub('', raw).strip()
    pua = [dict(column=i, code=f'U+{ord(c):04X}', reading=None) for i, c in enumerate(raw, 1) if '\ue000' <= c <= '\uf8ff']
    return dict(line=number, sha256=digest(raw), text=raw, column=len(raw)-len(raw.lstrip())+1, end=len(raw.rstrip()),
                bare=bare, marks=marks, segments=segments, afterLastMark=start+1 if start and start < len(raw) else None,
                verse=bool(bare and segments), privateUse=pua, printedPage=None, pitches=None, checkedTitle=None)


def previous_line(row):
    if not row['bare']:
        reason = 'empty'
    elif row['verse']:
        reason = 'verse'
    elif len(row['bare']) > 16:
        reason = 'long'
    else:
        reason = 'candidate'
    return dict(line=row['line'], sha256=row['sha256'], bare=row['bare'], kind=reason)


def counts(rows):
    marks = [m for r in rows for m in r['marks']]
    return dict(nonblank=len(rows), headings=sum(bool(r['heading']) for r in rows),
                samples=sum(bool(r['sample']) for r in rows), marks=len(marks), kinds=Counter(m['kind'] for m in marks),
                aliasLines=sum(any(m['alias'] for m in r['marks']) for r in rows),
                incipitNotes=[r['line'] for r in rows if any(m['incipit'] for m in r['marks'])],
                privateUse=Counter(p['code'] for r in rows for p in r['privateUse']),
                privateUseLines=sum(bool(r['privateUse']) for r in rows),
                previous=Counter(r['previous']['kind'] for r in rows if r['verse']),
                verses=sum(r['verse'] for r in rows))


def index(lines):
    require(lines[0].strip() == '钦定曲谱 - (清)王奕清', 'work title')
    prior = qupu_index.index(lines)
    samples = {n: dict(sectionLine=a, sectionTitle=h, title=t, variant=v) for a, h, n, t, v in qupu(lines)}
    volumes, all_rows, cues, north = [], [], [], []
    for item in prior['volumes']:
        summary, rows = item['summary'], []
        volume = summary['volume']
        active, unresolved = None, None
        title = lines[summary['first']-1].strip()
        require(title.startswith('御定曲谱卷'), f'volume {volume} title')
        for old in item['locations']:
            n = old['line']
            raw = lines[n-1]
            row = location(n, raw)
            sign = heading(n, volume, raw)
            if sign:
                active, unresolved = n, None
                if sign['kind'] == '北曲宫调':
                    north.append(n)
            require((n in samples) == old['confirmedTitle'], f'legacy sample {n}')
            row.update(heading=sign, headingLine=active, unresolvedAfter=unresolved, inline=None,
                       sample=samples.get(n), previous=previous_line(rows[-1]) if row['verse'] and rows else None)
            if volume >= 5 and (cue := INLINE.search(raw.rstrip())):
                row['inline'] = dict(column=cue.start()+1, end=cue.end(), label=cue[0])
                cues.append(n)
                active, unresolved = None, n
            rows.append(row)
        volumes.append(dict(volume=volume, title=title, first=summary['first'], endExclusive=summary['endExclusive'],
                            counts=counts(rows), rows=rows))
        all_rows.extend(rows)
    total = counts(all_rows)
    require(north == NORTH and cues == [3972, 6518], 'mode and inline positions')
    require(total['nonblank'] == 3207 and total['samples'] == 130 and total['verses'] == 1176, 'text coverage')
    require(total['marks'] == 13768 and total['kinds']['韵'] == 8801 and total['kinds']['句'] == 2773,
            f"mark counts {total['kinds']}")
    require(total['aliasLines'] == 95 and len(total['privateUse']) == 52 and total['privateUse'].total() == 160
            and total['privateUseLines'] == 143, 'aliases or private use')
    require(total['previous'] == dict(candidate=1144, long=7, verse=20, empty=5), f"previous {total['previous']}")
    repo, commit, path, sha256 = SOURCES['qupu']
    return dict(source=dict(repository=repo, commit=commit, path=path, sha256=sha256, title=lines[0]),
                totals=total, volumes=volumes)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    result = index(source(args.root, 'qupu').decode().splitlines())
    json_file(args.output, result)
    print({k: v for k, v in result['totals'].items() if k != 'privateUse'})
