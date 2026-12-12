"""核对昆曲原页的字框与音符，按页定位尺八纸谱并清点独立数字谱。"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

from audit_report import check
from saraga import digest
from world import json_file


DIGESTS = {
    '107_gold.json': 'e769fc5b27ef2aa768e10dc7fe63943938c33aaf8b5dc66a59d9f4de6d1dbe23',
    '107_alignment.json': '0ce8a242b86900150339363c49e312ed329a0e5c3cff2e623a8e0f9391442c6f',
    '107.musicxml': '0e18fa6b2cc2fe046ac611ca1046111c268001e2457cb74605ce0099c25dab9a',
    '107.jpg': 'c81cdee965ed055703b4de80daab4f654fb02eca08527c08bb4e82e8223a196e',
    'Kyorei.pdf': '5a393c04519a0e217658b5d45a10e750805a9a8c6658f5c8683993a6a21fa2ce',
    'Choshi.pdf': 'c25f1eb0a669b3d18107839c2d8709cec3d076d1a63bc29442effe1ca7a5bbf3',
}
PAGES = {'Kyorei': [('2022/2/15',), ('2022/2/16',)],
         'Choshi': [('February 2024', 'January 2026'), ('February 2024',)]}
DIGITAL = {'kojo-no-tsuki': (44, 0), 'kuroda-bushi': (43, 0), 'sakura-sakura': (43, 0),
           'shika-no-tone': (35, 4), 'tsuru-no-sugomori': (38, 3)}
DIGITAL_DIGEST = '5b010eceebc63cb380567b020ff19e9f5189322ae3447e2187210c1010787400'


def read(directory, name):
    raw = (directory / name).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == DIGESTS[name], f'{name} digest')
    return raw


def dimensions(image):
    check(image.startswith(b'\xff\xd8'), 'JPEG header')
    offset = 2
    while offset + 9 <= len(image):
        check(image[offset] == 255, 'JPEG segment')
        kind = image[offset+1]
        length = int.from_bytes(image[offset+2:offset+4], 'big')
        check(length >= 2 and offset+2+length <= len(image), 'JPEG length')
        if kind in (192, 193, 194):
            return int.from_bytes(image[offset+7:offset+9], 'big'), int.from_bytes(image[offset+5:offset+7], 'big')
        offset += length+2
    raise ValueError('JPEG frame')


def box(values, width, height):
    x0, y0, x1, y1 = values
    check(0 <= x0 < x1 <= width and 0 <= y0 < y1 <= height, 'page bounds')
    return tuple(values)


def xml_events(root):
    check(root.tag == 'score-partwise' and len(root.findall('part')) == 1, 'XML score')
    notes, rests = [], []
    divisions = None
    for measure in root.findall('part/measure'):
        divisions = measure.findtext('attributes/divisions', divisions)
        for position, note in enumerate(measure.findall('note'), 1):
            event = dict(measure=measure.get('number'), position=position, divisions=int(divisions),
                         duration=int(note.findtext('duration')), lyric=note.findtext('lyric/text'),
                         syllabic=note.findtext('lyric/syllabic'))
            extension = note.find('lyric/extend')
            event['extend'] = None if extension is None else extension.get('type')
            if note.find('rest') is not None:
                check(note.find('pitch') is None and note.find('lyric') is None, 'rest fields')
                rests.append(event)
                continue
            check(not rests and note.find('pitch/alter') is None, 'pitch sequence')
            event['pitch'] = note.findtext('pitch/step') + note.findtext('pitch/octave')
            notes.append(event)
    check((len(notes), len(rests)) == (89, 3), 'XML counts')
    return notes, rests


def kunqu(gold, aligned, xml, size):
    check(size == (gold['page_w'], gold['page_h']) == (1653, 2338), 'page dimensions')
    index = {}
    for i, entry in enumerate(gold['lyrics'], 1):
        key = box(entry['bbox'], *size)
        check(key not in index, 'duplicate lyric box')
        index[key] = i, entry['char']
    check(len(index) == len(aligned) == 41, 'lyric coverage')
    notes, rests = xml_events(xml)
    cursor, characters, used = 0, [], set(index)
    for number, row in enumerate(aligned, 1):
        key = box(row['lyric_bbox'], *size)
        check(key in index, f'unknown or repeated box {number}')
        original, char = index.pop(key)
        check(row['lyric_label'] == char, f'character {number}')
        events = []
        count = len(row['pitches'])
        for i, pitch in enumerate(row['pitches']):
            placement = box(pitch['bbox'], *size)
            check(placement not in used, f'duplicate pitch box {number}')
            used.add(placement)
            check(cursor < len(notes), 'extra pitch')
            event = notes[cursor]
            check(pitch['label'] == 'note-' + event['pitch'], f'pitch {cursor+1}')
            if not i:
                expected = (char, 'begin' if count > 1 else 'single', None)
            elif i == count-1:
                expected = (None, 'end', 'stop')
            else:
                expected = (None, 'middle', 'continue')
            check((event['lyric'], event['syllabic'], event['extend']) == expected, f'lyric extension {number}')
            cursor += 1
            events.append(dict(index=cursor, bbox=placement, label=pitch['label'], **event))
        characters.append(dict(goldIndex=original, alignmentIndex=number, column=row['column'], char=char,
                               bbox=key, events=events))
    check(not index and cursor == len(notes), 'unmatched page content')
    unpitched = [r['alignmentIndex'] for r in characters if not r['events']]
    check(unpitched == [16], 'empty pitch group')
    return dict(source=gold['_source'], pageSize=size, characters=characters, withoutPitch=unpitched,
                lyricCount=sum(n['lyric'] is not None for n in notes), extensions=sum(bool(n['extend']) for n in notes),
                pitched=cursor, rests=rests)


def compact(text):
    return ''.join(text.split()).casefold()


def score_page(name, page, text):
    lines = text.splitlines()
    collapsed = compact(text)
    title = {'Kyorei': '虚鈴', 'Choshi': '調子'}[name]
    for token in ('Jin Nyodo', '普大寺所傳', '倉橋容堂記', f'神如道記「{title}」', f'Fudaiji {name}'):
        check(compact(token) in collapsed, f'{name} page {page} attribution {token}')
    tozan = '都山譜' in collapsed and 'tozanstyle' in collapsed
    check(tozan == (name == 'Kyorei' and page == 2), f'{name} page {page} style')
    dates = [d for d in dict.fromkeys(d for group in PAGES[name] for d in group) if compact(d) in collapsed]
    check(tuple(dates) == PAGES[name][page-1], f'{name} page {page} dates {dates}')
    markers = {}
    for line, value in enumerate(lines, 1):
        for match in re.finditer('[①-⑳]', value):
            key = ord(match[0])-ord('①')+1
            check(key not in markers, f'{name} duplicate number {key}')
            markers[key] = dict(page=page, line=line, column=match.start()+1, symbol=match[0])
    check(sorted(markers) == list(range(1, 20)), f'{name} page {page} numbers')
    footer = [dict(line=i, text=s.strip()) for i, s in enumerate(lines, 1)
              if any(compact(t) in compact(s) for t in (*dates, '都山譜', 'Tozan', '倉橋容堂記'))]
    return dict(page=page, title=title, source='神如道記', transmission='普大寺所傳', credit='倉橋容堂記',
                style='都山譜' if tozan else None, dates=dates, footer=footer, markers=markers, ornaments=None, tuning=None)


def paper(name, raw):
    output = subprocess.check_output(['pdftotext', '-enc', 'UTF-8', '-layout', '-', '-'], input=raw)
    pages = output.decode('utf-8').rstrip('\f\r\n').split('\f')
    check(len(pages) == 2, f'{name} pages')
    first, second = [score_page(name, i, text) for i, text in enumerate(pages, 1)]
    pairs = [dict(number=i, first=first['markers'][i], second=second['markers'][i]) for i in range(1, 20)]
    return dict(name=name, pages=[first, second], pairs=pairs, datesDiffer=first['dates'] != second['dates'])


def digital(directory):
    files = {f'{name}.json': (directory / f'{name}.json').read_bytes() for name in DIGITAL}
    check(digest(files) == DIGITAL_DIGEST, 'Kinko digest')
    scores = []
    for name, (length, rests) in DIGITAL.items():
        score = json.loads(files[f'{name}.json'])
        notes = score['notes']
        check(score['style'] == 'kinko' and len(notes) == length and sum(n.get('rest', False) for n in notes) == rests,
              f'{name} Kinko notes')
        events = [dict(index=i, **note) for i, note in enumerate(notes, 1)]
        scores.append(dict(file=f'{name}.json', title=score['title'], composer=score['composer'], style=score['style'],
                           rests=rests, events=events))
    check(sum('accidental' in n for score in scores for n in score['events']) == 1, 'accidental count')
    return scores


def study(directory):
    page = kunqu(json.loads(read(directory, '107_gold.json')), json.loads(read(directory, '107_alignment.json')),
                 ET.fromstring(read(directory, '107.musicxml')), dimensions(read(directory, '107.jpg')))
    return dict(sha256=DIGESTS, kunqu=page, papers=[paper(name, read(directory, name+'.pdf')) for name in PAGES],
                digitalSha256=DIGITAL_DIGEST, digital=digital(directory))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.sources)
    json_file(args.output, report)
    print({k: report['kunqu'][k] for k in ('lyricCount', 'extensions', 'pitched', 'withoutPitch')})
    print([(s['name'], len(s['pairs'])) for s in report['papers']], [len(s['events']) for s in report['digital']])
