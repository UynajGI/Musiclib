"""按卷对读《御定曲谱》两种电子本，保留原字位置、异形页标和图像索引空缺。"""
import argparse
from collections import Counter, defaultdict
from difflib import SequenceMatcher
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from zipfile import ZipFile

import qupu_lines
from world import json_file, require, source


BOOK = 'KR' + '4j0089'
TEXT = dict(commit='cce89c9a1c789e2ff6f07b0f3a850731013fe12d',
            sha256='70bf96285166e9a4231fe77203c7ad9a7d4b6693fc75aaacb5ae475a1cdc06b7',
            members='bf318a8622fa3a4e2d6480f10a3a3353144adb2a32f123cfc7532858f6e36161')
IMAGES = dict(commit='32db2d05411a8ea061711fd6326f4251ba413685',
              sha256='4122623630405c819b8dd78800b6b0c77ac427fde356d336d40c320856c4b25e',
              members='a195dfb81cf253368ecfdf20961c62a89159db2526dca7251cf48aa2001eb275')
CONVERSION = 'cd6ef38e44f8f779f5a26a1f466708a9590b5871d2b1733c94404b3b1448f428'
COUNTS = [18, 32, 6, 58, 8, 58, 8, 56, 6, 38, 8, 96, 8, 82, 6, 80, 10, 104, 4, 46, 6, 54, 6, 59, 10, 112, 4, 44]
FILES = [f'{BOOK}_{n:03}.txt' for n in range(28)]
EXCEPTION = f'{BOOK}_WYG_WYG1496-0599b'
LINK = re.compile(r'\[\[file:([^:]+)::([^\]]+)\]\[([^\]]+)\]\]')
PAGE = re.compile(r'<pb:([^>]+)>')
IMAGE = re.compile(r'WYG1496/WYG1496-(\d{4})([abcd])\.png')
OLD_MARK = re.compile(r'【([韵句])[^【】]*】')
WYG_MARK = re.compile(r'\(([韻句])[^()]*\)')
VOLUMES = ('首', '一', '二', '三', '四', '五', '六', '七', '八', '九', '十', '十一', '十二', '末')


def originals(path, version, images):
    with path.open('rb') as stream:
        require(hashlib.file_digest(stream, 'sha256').hexdigest() == version['sha256'], f'archive digest {path.name}')
    digest, files = hashlib.sha256(), {}
    with ZipFile(path) as archive:
        require(archive.comment == version['commit'].encode(), f'commit {path.name}')
        for name in sorted(archive.namelist()):
            member = PurePosixPath(name)
            if images and (member.parent.name != 'imglist' or member.name not in FILES):
                continue
            if not images and member.suffix not in ('.org', '.txt'):
                continue
            require(member.name not in files, f'duplicate {name}')
            raw = archive.read(name)
            digest.update(member.name.encode() + b'\0' + raw)
            files[member.name] = raw.decode('utf-8')
    require(set(files) == set(FILES) | (set() if images else {'Readme.org'}), 'archive inventory')
    require(digest.hexdigest() == version['members'], 'member digest')
    return files


def image_index(text, n):
    result = {}
    for line, raw in enumerate(text.splitlines(), 1):
        key, label, path = raw.split('\t')
        page = label.removeprefix('WYG ')
        require(page.startswith(f'{n:03}-') and key == page + '00' and label == 'WYG ' + page, f'index {n} {line}')
        mark = f'{BOOK}_WYG_{page}'
        match = IMAGE.fullmatch(path)
        require(match and mark not in result, f'image {n} {line}')
        serial = int(match[1])*4 + 'abcd'.index(match[2])
        result[mark] = dict(line=line, key=key, label=label, path=path, serial=serial)
    return result


def document(text, images, n):
    chars, positions, pages, directory = [], [], [], []
    for line, raw in enumerate(text.splitlines(), 1):
        if marker := PAGE.search(raw):
            require(not PAGE.sub('', raw).replace('¶', '').strip(), f'mixed page marker {n} {line}')
            tag = marker[1]
            pages.append(dict(tag=tag, line=line, column=marker.start()+1, start=len(chars), image=images.get(tag)))
            continue
        if not pages:
            continue
        for piece in re.finditer(r'[^¶\s]+', raw):
            if n % 2 == 0:
                directory.append(dict(tag=pages[-1]['tag'], line=line, column=piece.start()+1, text=piece[0]))
            chars.extend(piece[0])
            positions.extend((pages[-1]['tag'], line, c+1) for c in range(piece.start(), piece.end()))
    regular = [f"{BOOK}_WYG_{n:03}-{i//2+1}{'ab'[i%2]}" for i in range(COUNTS[n]+(n == 23))]
    tags = regular.copy()
    if n == 23:
        tags[3] = EXCEPTION
        del regular[3]
    require([p['tag'] for p in pages] == tags, f'page order {n}')
    require(list(images) == regular, f'image order {n}')
    for page, stop in zip(pages, [p['start'] for p in pages[1:]] + [len(chars)], strict=True):
        page['stop'] = stop
    compact = ''.join(chars)
    require(not re.search(r'[\ue000-\uf8ff]', compact), f'private character {n}')
    return dict(member=FILES[n], pages=pages, directory=directory, text=compact, positions=positions)


def catalogue(readme, books):
    labels = [('御定曲譜 總目', 0, '1a'), ('凡例', 0, '5a'), ('卷首', 1, '1a')]
    for v, numeral in enumerate(VOLUMES[1:], 1):
        labels.extend([(f'卷{numeral}目録', 2*v, '1a'), (f'卷{numeral}', 2*v+1, '1a')])
    entries = []
    for line, raw in enumerate(readme.splitlines(), 1):
        if link := LINK.search(raw):
            entries.append(dict(line=line, member=link[1], tag=f'{BOOK}_WYG_{link[2]}', title=link[3]))
    for entry, (title, n, leaf) in zip(entries, labels, strict=True):
        require(entry['title'] == title and entry['member'] == FILES[n], f'contents {title}')
        tag = f'{BOOK}_WYG_{n:03}-{leaf}'
        require(entry['tag'] == tag and any(page['tag'] == tag for page in books[n]['pages']), f'contents {tag}')
    return entries


def page_inventory(books):
    pages = [page for book in books for page in book['pages']]
    images = [p['image'] for p in pages if p['image']]
    require([p['tag'] for p in pages if not p['image']] == [EXCEPTION], 'unindexed page marker')
    require(len({im['path'] for im in images}) == len(images) == 1027, 'image inventory')
    steps, gaps = Counter(), []
    for left, right in zip(images, images[1:]):
        steps[right['serial'] - left['serial']] += 1
        for serial in range(left['serial'] + 1, right['serial']):
            number, index = divmod(serial, 4)
            gaps.append(dict(before=left['path'], after=right['path'], identifier=f"WYG1496-{number:04}{'abcd'[index]}"))
    require(steps == {1: 1015, 2: 1, 3: 10} and len(gaps) == 21, f'image steps {steps}')
    return dict(markers=len(pages), indexed=len(images), steps=steps, gaps=gaps, missingPrintedPages=None,
                imagesInspected=False, documents=[dict(member=b['member'], pages=b['pages']) for b in books])


def conversion(books):
    chars = sorted(set(''.join(book['text'] for book in books[1::2])))
    result = subprocess.check_output(['uconv', '-x', 'Traditional-Simplified'], input='\n'.join(chars), encoding='utf-8')
    simplified = result.split('\n')
    require(len(chars) == len(simplified) == 4040 and all(len(c) == 1 for c in simplified), 'ICU character table')
    pairs = ''.join(a+b for a, b in zip(chars, simplified, strict=True))
    require(qupu_lines.digest(pairs) == CONVERSION, 'ICU conversion digest')
    table = str.maketrans(''.join(chars), ''.join(simplified))
    table.update(str.maketrans('()', '【】'))
    return table


def legacy_text(rows):
    chars, positions, bounds = [], [], []
    for row in rows:
        start = len(chars)
        for i, c in enumerate(row['text'], 1):
            if not c.isspace():
                chars.append(c)
                positions.append((row['line'], i))
        bounds.append((start, len(chars)))
    return dict(text=''.join(chars), positions=positions), bounds


def span(data, start, stop):
    loc = data['positions']
    if start == stop:
        return dict(start=start, stop=stop, text='', before=loc[start-1] if start else None,
                    after=loc[start] if start < len(loc) else None)
    return dict(start=start, stop=stop, text=data['text'][start:stop], first=loc[start], last=loc[stop-1])


def align(old, wyg, table):
    a, b = old['text'], wyg['text'].translate(table)
    matcher = SequenceMatcher(None, a, b, autojunk=False)
    forward, reverse = [None] * len(a), [None] * len(b)
    for i, j, size in matcher.get_matching_blocks():
        forward[i:i+size] = range(j, j+size)
        reverse[j:j+size] = range(i, i+size)
    old['toWyg'], wyg['toLegacy'] = forward, reverse
    changes = [dict(kind=kind, legacy=span(old, i, k), wyg=span(wyg, j, l))
               for kind, i, k, j, l in matcher.get_opcodes() if kind != 'equal']
    return changes


def punctuation(data, expression, mapping, opposite):
    marks = []
    for match in expression.finditer(data['text']):
        at = match.start(1)
        target = mapping[at]
        marks.append(dict(kind=match[1], index=at, position=data['positions'][at],
                          counterpart=target if target in opposite else None, **span(data, *match.span())))
    return marks


def punctuation_pair(old, wyg):
    old_starts = {m.start(1) for m in OLD_MARK.finditer(old['text'])}
    wyg_starts = {m.start(1) for m in WYG_MARK.finditer(wyg['text'])}
    left = punctuation(old, OLD_MARK, old['toWyg'], wyg_starts)
    right = punctuation(wyg, WYG_MARK, wyg['toLegacy'], old_starts)
    same = [m['kind'] for m in left] == [m['kind'].replace('韻', '韵') for m in right]
    return dict(legacy=left, wyg=right, sameSequence=same)


def unmatched(text):
    stack, extra = [], []
    for i, c in enumerate(text):
        if c == '(':
            stack.append(i)
        elif c == ')' and stack:
            stack.pop()
        elif c == ')':
            extra.append(i)
    return sorted(stack + extra)


def line_report(row, bounds, old, wyg, titles, table):
    start, stop = bounds
    mapping = old['toWyg']
    indices = [j for j in mapping[start:stop] if j is not None]
    pages = list(dict.fromkeys(wyg['positions'][j][0] for j in indices))
    private = []
    for i in range(start, stop):
        c = old['text'][i]
        if not '\ue000' <= c <= '\uf8ff':
            continue
        candidate = None
        if start < i < stop-1 and mapping[i-1] is not None and mapping[i+1] == mapping[i-1]+2:
            candidate = span(wyg, mapping[i-1]+1, mapping[i-1]+2)
        private.append(dict(code=f'U+{ord(c):04X}', position=old['positions'][i], candidate=candidate, reading=None))
    title = row['sample']['title'] if row['sample'] else row['bare']
    candidates = titles.get(title.translate(table), []) if not row['verse'] else []
    return dict(line=row['line'], sha256=row['sha256'], start=start, stop=stop, matched=len(indices),
                matchedPages=pages, complete=len(indices) == stop-start, verse=row['verse'], sample=row['sample'],
                titleCandidates=candidates, privateUse=private, checkedTitle=None, pitches=None)


def volume_report(volume, old_directory, catalogue_file, body, table):
    v = volume['volume']
    old, bounds = legacy_text(volume['rows'])
    wyg = dict(text=body['text'], positions=body['positions'])
    changes = align(old, wyg, table)
    marks = punctuation_pair(old, wyg)
    titles = defaultdict(list)
    for token in catalogue_file['directory']:
        titles[token['text'].translate(table)].append(token)
    lines = [line_report(row, pair, old, wyg, titles, table) for row, pair in zip(volume['rows'], bounds, strict=True)]
    require(all(r['matched'] for r in lines), f'unmapped row {v}')
    require(all(4*r['matched'] >= 3*(r['stop']-r['start']) for r in lines if r['verse']), f'verse coverage {v}')
    stray = unmatched(wyg['text'])
    require(stray == ([628] if v == 12 else []), f'unpaired parentheses {v} {stray}')
    counts = dict(legacy=len(old['text']), wyg=len(wyg['text']), matched=sum(r['matched'] for r in lines),
                  lines=len(lines), complete=sum(r['complete'] for r in lines), verses=sum(r['verse'] for r in lines),
                  samples=sum(bool(r['sample']) for r in lines), completeSamples=sum(r['complete'] for r in lines if r['sample']),
                  legacyMarks=len(marks['legacy']), wygMarks=len(marks['wyg']))
    return dict(volume=v, title=volume['title'], directoryLine=old_directory, body=body['member'],
                directory=catalogue_file['member'], tokens=catalogue_file['directory'], lines=lines,
                legacy=old, wyg=wyg, changes=changes, punctuation=marks, counts=counts,
                unmatchedParentheses=[span(wyg, i, i+1) for i in stray])


def summary(volumes):
    totals = Counter()
    for volume in volumes:
        totals.update(volume['counts'])
    expected = dict(legacy=150126, wyg=150857, matched=148502, lines=3207, complete=2230, verses=1176,
                    samples=130, completeSamples=123, legacyMarks=11574, wygMarks=11588)
    require(totals == expected, f'coverage {totals}')
    changed = {v['volume']: (v['counts']['wygMarks'], v['counts']['legacyMarks'])
               for v in volumes if not v['punctuation']['sameSequence']}
    require(changed == {5: (1167, 1165), 6: (1067, 1066), 8: (1198, 1197), 12: (1462, 1463), 13: (719, 708)},
            f'mark sequences {changed}')
    kinds = Counter(m['kind'] for v in volumes for m in v['punctuation']['wyg'])
    require(kinds == {'韻': 8812, '句': 2776}, f'WYG marks {kinds}')
    private = [p for v in volumes for r in v['lines'] for p in r['privateUse']]
    candidates = defaultdict(Counter)
    for item in private:
        if item['candidate']:
            candidates[item['code']][item['candidate']['text']] += 1
    supported = sum(c.total() for c in candidates.values())
    require(len(private) == 160 and supported == 121, f'private candidates {supported}')
    return dict(totals=totals, differentSequences=changed, wygMarks=kinds, privateUse=len(private),
                candidatePositions=supported, candidates=candidates,
                uniqueCandidateCodes=sum(len(c) == 1 for c in candidates.values()))


def study(root, text_zip, image_zip):
    legacy_lines = source(root, 'qupu').decode().splitlines()
    legacy = qupu_lines.index(legacy_lines)
    texts, images = originals(text_zip, TEXT, False), originals(image_zip, IMAGES, True)
    books = [document(texts[name], image_index(images[name], n), n) for n, name in enumerate(FILES)]
    contents = catalogue(texts['Readme.org'], books)
    inventory = page_inventory(books)
    table = conversion(books)
    volumes = []
    for v, item in enumerate(legacy['volumes']):
        directory = dict(line=v+1, text=legacy_lines[v]) if v else None
        volumes.append(volume_report(item, directory, books[2*v], books[2*v+1], table))
    report = summary(volumes)
    report.update(legacy=legacy['source'], repository='kanripo/'+BOOK, textArchive=TEXT, imageArchive=IMAGES,
                  conversionSha256=CONVERSION, contents=contents, inventory=inventory,
                  volumes=[dict(volume=v['volume'], body=v['body'], title=v['title'], counts=v['counts']) for v in volumes])
    return report, volumes


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path)
    cli.add_argument('text', type=Path)
    cli.add_argument('images', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report, volumes = study(args.root, args.text, args.images)
    args.output.mkdir()
    json_file(args.output / 'index.json', report)
    for v in volumes:
        path = args.output / f"volume-{v['volume']:02}.json"
        path.write_text(json.dumps(v, ensure_ascii=False, separators=(',', ':')) + '\n', encoding='utf-8')
    print(report['totals'], report['candidatePositions'], report['uniqueCandidateCodes'])
