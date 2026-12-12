"""静态读取 kotekan 双声部、古巴节奏型和鼓乐入奏信号。"""
import argparse
import hashlib
from html.parser import HTMLParser
from pathlib import Path
import re

from audit_report import check
from world import json_file


DIGESTS = {
    'kotekan_intro.ly': '2043bf8232da3d3c225e64ff1c6b8dc0877aaf4b4355eb723f30ed08a79798b8',
    'patterns.js': '6dc80f486294bacc48cdab72762a23b2afad2b80ee72efcc24582756887c70fe',
    'Kuku.html': '1258dbcfa4cc1d4a326d3401a72f81c4f3953c68af61e3b67ed4bb98cfb1e753',
    'Sunu.html': '931ea62fdb0ca7040173c6e41118c459a7c1080d6392e34ae949a2c365b1368f',
    'Yankadi.html': 'ea7fa897d54805fbe83bd6ee97e9bff4326eeb45ff20b3f810e3650ad03ef27f',
    'Macrou.html': 'a2fe356d3860ad7b24c36c72aa398939413488ca395cd483380a973f4de12c9e',
}
DRUMS = {'Kuku': (3, 4, 2), 'Sunu': (2, 4, 4), 'Yankadi': (2, 3, 4), 'Macrou': (1, 4, 0)}
PATTERN = re.compile(r'(\w+):\s+\{name:"([^"]+)", steps:(\d+), hits:\[([\d,]+)\], '
                     r'instrument:"(clave|campana|cata)"(?:, sticking:"([RLF. |]+)")?\},')


def read_source(directory, name):
    raw = (directory / name).read_bytes()
    check(hashlib.sha256(raw).hexdigest() == DIGESTS[name], f'{name} digest')
    return raw.decode('utf-8-sig')


def part(lines, name, first, last):
    check(lines[first-1] == name + r' = \relative {' and lines[first].strip() == r'\key a \major'
          and lines[last-1].strip() == '}', f'{name} bounds')
    ticks, bars, events, attacks = 0, [], [], []
    for line in range(first+2, last):
        for token in lines[line-1].split():
            if token == '|':
                bars.append(ticks)
                continue
            match = re.fullmatch(r"([aeiou]'?|r)(8|16)", token)
            check(match, f'{name} token line {line}')
            pitch, value = match.groups()
            duration = 16 // int(value)
            if pitch != 'r':
                attacks.append(ticks)
            events.append(dict(line=line, slot=ticks, length=duration, pitch=None if pitch == 'r' else pitch))
            ticks += duration
    check(bars == [16] and ticks == 32, f'{name} bars')
    return dict(name=name, lines=[first, last], key='a major', slots=ticks, attacks=attacks, events=events)


def kotekan(text):
    lines = text.splitlines()
    a = part(lines, 'polos', 200, 212)
    b = part(lines, 'sangsih', 214, 227)
    p, q = set(a['attacks']), set(b['attacks'])
    overlap, empty = sorted(p & q), sorted(set(range(32)) - p - q)
    check((len(p), len(q)) == (22, 23) and not empty, 'kotekan coverage')
    check(overlap == [2, 5, 8, 11, 13, 15, 16, 17, 18, 21, 24, 27, 30], 'kotekan simultaneous')
    return dict(score='kotekan_intro.ly', parts=[a, b], simultaneous=overlap, empty=empty, exclusive=not overlap)


def patterns(text):
    records = {}
    for number, line in enumerate(text.splitlines()[10:19], 11):
        match = PATTERN.fullmatch(line.strip())
        check(match, f'pattern line {number}')
        key, name, steps, strokes, instrument, sticking = match.groups()
        steps = int(steps)
        hits = list(map(int, strokes.split(',')))
        check(key not in records and steps in (12, 16) and sorted(set(hits)) == hits and hits[-1] < steps,
              f'pattern hits {key}')
        if sticking:
            sides = [part.split() for part in sticking.split('|')]
            check([len(s) for s in sides] == [steps//2]*2, f'pattern bars {key}')
            check(hits == [i for i, symbol in enumerate(sides[0]+sides[1]) if symbol != '.'], f'sticking {key}')
        records[key] = dict(line=number, label=name, instrument=instrument, steps=steps, count=len(hits),
                            hits=hits, sticking=sticking)
    check(len(records) == 9, 'pattern count')
    son, rumba = records['tresdos']['hits'], records['dostres']['hits']
    check(son == [0, 3, 6, 10, 12] and rumba == [0, 3, 7, 10, 12], 'clave examples')
    shifts = {key: sorted((x+8) % 16 for x in hits) for key, hits in [('son', son), ('rumba', rumba)]}
    return dict(patterns=records, swapBars=shifts, common=sorted(set(son) & set(rumba)),
                dostresEqualsSwappedSon=rumba == shifts['son'])


class DrumParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.voices = []

    def handle_starttag(self, tag, attrs):
        if tag != 'djembe-rhythm':
            return
        line = self.getpos()[0]
        row = dict(attrs)
        required = {'instrument', 'name', 'bpb', 'rhythm', 'start', 'loop'}
        check(len(row) == len(attrs) and required <= row.keys() <= required | {'gain'}, f'attributes line {line}')
        check(row['bpb'] in ('3', '4') and re.fullmatch(r'\d+m', row['start']) and row['loop'] in ('true', 'false')
              and re.fullmatch(r'[BbTtSs-]+', row['rhythm']), f'rhythm line {line}')
        hits = [i for i, symbol in enumerate(row['rhythm']) if symbol != '-']
        bpb, measures = int(row['bpb']), int(row['start'][:-1])
        offset = 2 * bpb * measures
        self.voices.append(dict(line=line, name=row['name'], instrument=row['instrument'], gain=row.get('gain'),
                                bpb=bpb, start=row['start'], offset=offset, loop=row['loop'] == 'true',
                                slots=len(row['rhythm']), hits=hits, firstPass=[offset+x for x in hits]))


def echo(signal, drum):
    half = drum['offset']
    check(half == signal['slots'] and half % drum['slots'] == 0, 'signal span')
    expected = {half+i for i in signal['hits']}
    reply = {start+i for start in range(half, 2*half, drum['slots']) for i in drum['hits']}
    return dict(drum=drum['name'], half=half, span=2*half, expected=sorted(expected), actual=sorted(reply),
                missing=sorted(expected-reply), extra=sorted(reply-expected), strictEcho=expected == reply,
                pitchedResponse=None)


def drums(name, text):
    parser = DrumParser()
    parser.feed(text)
    parser.close()
    voices = parser.voices
    count, bpb, start = DRUMS[name]
    check(len(voices) == count and all(v['bpb'] == bpb and v['hits'] for v in voices), f'{name} voices')
    signals = [v for v in voices if v['name'] == 'Signal']
    parts = [v for v in voices if v['name'] != 'Signal']
    check(len(signals) == int(start > 0) and all(v['start'] == '0m' and not v['loop'] for v in signals),
          f'{name} signal')
    check(all(v['start'] == f'{start}m' and v['loop'] for v in parts), f'{name} entry')
    return dict(score=name, voices=voices, comparisons=[echo(s, d) for s in signals for d in parts])


def study(directory):
    return dict(sha256=DIGESTS, kotekan=kotekan(read_source(directory, 'kotekan_intro.ly')),
                cuba=patterns(read_source(directory, 'patterns.js')),
                drums=[drums(name, read_source(directory, f'{name}.html')) for name in DRUMS])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.sources)
    json_file(args.output, report)
    print(report['kotekan']['simultaneous'], report['cuba']['swapBars'])
    for score in report['drums']:
        print(score['score'], len(score['voices']), [p['strictEcho'] for p in score['comparisons']])
