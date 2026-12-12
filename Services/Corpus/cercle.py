"""按原谱的 call 与 groove 次序核对八首鼓谱，并对读 Kuku 的两个版本。"""
import argparse
import hashlib
from pathlib import Path
import re

from audit_report import check
from rhythm_scores import DIGESTS, drums, echo, read_source
from world import json_file


COMMIT = '34c39d62e1b68c4ec7e6a8d16e741d4343dad4c7'
SHA256 = '3932b9c7a40c9f0543781ff82a7e2c3421f424c31ffd655ea9a643f708233d88'
LINES = [25, 41, 54, 68, 83, 97, 114, 127]
SOURCES = {'S1': 'Paul Nas', 'S2': 'Michael Pluznick', 'S3': 'Upbeat Studio', 'S4': 'B. Michael Williams'}
CUE = re.compile(r'id = "(\w+)", name = "([^"]+)", family = "mandingue", P = (12|16),')
ORIGIN = re.compile(r'origin_short = "([^"]+)", src = "([^"]+)", conf = "([^"]+)",')
STROKES = re.compile(r'(call|djembe1|djembe2) = "([BTSf. ]+)",')


def rhythm(line, name, symbols):
    code = symbols.replace(' ', '')
    hits = [i for i, v in enumerate(code) if v != '.']
    check(hits, f'empty rhythm line {line}')
    return dict(line=line, name=name, slots=len(code), hits=hits, symbols=code,
                flam=[i for i, v in enumerate(code) if v == 'f'])


def pieces(text):
    lines = text.splitlines()
    starts = [i for i, row in enumerate(lines, 1) if CUE.fullmatch(row.strip())]
    check(starts == LINES, 'mandingue inventory')
    result = []
    for i, first in enumerate(starts):
        key, title, size = CUE.fullmatch(lines[first-1].strip()).groups()
        slots = int(size)
        origin = re.fullmatch(r'origin = "([^"]+)",', lines[first].strip())
        details = ORIGIN.fullmatch(lines[first+1].strip())
        check(origin and details, f'{key} provenance')
        place, src, confidence = details.groups()
        labels = src.partition(';')[0].split()
        check(labels and set(labels) <= SOURCES.keys(), f'{key} reference')
        parts = {}
        stop = starts[i+1] if i+1 < len(starts) else 136
        for number in range(first+3, stop):
            match = STROKES.fullmatch(lines[number-1].strip())
            if not match:
                continue
            name, symbols = match.groups()
            check(name not in parts, f'{key} duplicate {name}')
            parts[name] = rhythm(number, name, symbols)
        check(set(parts) == {'call', 'djembe1', 'djembe2'}, f'{key} parts')
        call = parts['call']
        check(call['slots'] == slots*(2 if key == 'sorsonet' else 1), f'{key} call length')
        responses = []
        for name in ('djembe1', 'djembe2'):
            drum = parts[name]
            check(drum['slots'] == slots, f'{key} {name} cycle')
            pair = echo(call, dict(**drum, offset=call['slots']))
            pair['cycles'] = call['slots']//slots
            pair['differences'] = sorted(set(pair['actual']) ^ set(pair['expected']))
            responses.append(pair)
        result.append(dict(id=key, line=first, name=title, family='mandingue', slots=slots,
                           meter='4/4' if slots == 16 else '12/8', slotsPerBeat=slots//4,
                           origin=origin[1], place=place, src=src, sources=[SOURCES[k] for k in labels],
                           confidence=confidence, readmeLine=227+i, parts=parts, comparisons=responses))
    return result


def cross(kuku, html):
    page = drums('Kuku', html)
    lines = html.splitlines()
    comparisons = []
    for role, voice in zip(('call', 'djembe1', 'djembe2'), page['voices'], strict=True):
        left = kuku['parts'][role]
        text = re.search(r'\brhythm="([BbTtSs-]+)"', lines[voice['line']-1])
        check(text and left['slots'] == voice['slots'] == 16, f'Kuku {role} length')
        right = text[1].upper().replace('-', '.')
        symbols = [i for i, (a, b) in enumerate(zip(left['symbols'], right, strict=True)) if a != b]
        attacks = sorted(set(left['hits']) ^ set(voice['hits']))
        comparisons.append(dict(role=role, luaLine=left['line'], htmlLine=voice['line'],
                                htmlStart=voice['start'], htmlBpb=voice['bpb'],
                                symbolsDifferent=symbols, hitsDifferent=attacks))
    return comparisons


def study(directory):
    raw = (directory / 'rhythms.lua').read_bytes()
    check(hashlib.sha256(raw).hexdigest() == SHA256, 'Lua digest')
    works = pieces(raw.decode('utf-8-sig'))
    counts = [[len(p['differences']) for p in w['comparisons']] for w in works]
    check(counts == [[6, 10], [6, 6], [11, 7], [7, 7], [1, 5], [6, 2], [4, 4], [11, 11]], f'echo {counts}')
    kuku = cross(works[0], read_source(directory, 'Kuku.html'))
    check([r['hitsDifferent'] for r in kuku] == [[11], [], []] and
          [r['symbolsDifferent'] for r in kuku] == [[0, 10, 11, 12], [], []], 'Kuku versions')
    return dict(commit=COMMIT, sha256=SHA256, htmlSha256=DIGESTS['Kuku.html'],
                scores=works, differenceCounts=counts, kuku=kuku)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    report = study(args.sources)
    json_file(args.output, report)
    print(report['differenceCounts'], report['kuku'])
