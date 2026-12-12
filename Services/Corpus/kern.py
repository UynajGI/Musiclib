"""读取同步的 **kern 谱行，保留行、列、原轨和延音段。"""
import re
from fractions import Fraction
from itertools import groupby

from audit_report import check
from details import height


def duration(token):
    match = re.search(r'(\d+)(\.*)', token)
    check(match is not None and '%' not in token and 'q' not in token.lower(), f'duration {token}')
    n = int(match[1])
    base = Fraction(4, n) if n else Fraction(4 * 2 ** len(match[1]))
    return base * (2 - Fraction(1, 2 ** len(match[2])))


def pitch(token):
    if 'r' in token:
        return None
    match = re.search(r'([A-Ga-g]+)([#n-]*)', token)
    check(match is not None and len(set(match[1])) == 1, f'pitch {token}')
    letters, accidental = match.groups()
    octave = 3 + len(letters) if letters.islower() else 4 - len(letters)
    return dict(letter=letters[0].upper(), octave=octave, alter=accidental.count('#') - accidental.count('-'))


def reorganize(columns, spines):
    result = []
    for merge, group in groupby(zip(columns, spines, strict=True), key=lambda pair: pair[0] == '*v'):
        items = list(group)
        if merge:
            check(len(items) >= 2 and len({s for _, s in items}) == 1, 'asynchronous join')
            result.append(items[0][1])
            continue
        for op, spine in items:
            check(op not in ('*x', '*+'), 'unsupported spine change')
            if op != '*-':
                result.extend([spine] * (2 if op == '*^' else 1))
    return result


def parse(text):
    spines, events, bars, counts = [], [], {}, []
    bar, fields, atoms = 0, 0, 0
    for line, raw in enumerate(text.splitlines(), 1):
        if not raw.strip() or raw.startswith('!!'):
            continue
        columns = raw.rstrip().split('\t')
        if raw.startswith('**'):
            check(not spines and all(c == '**kern' for c in columns), f'line {line} spine type')
            spines = [(i, Fraction(0)) for i in range(len(columns))]
            counts = [0] * len(spines)
            continue
        check(len(columns) == len(spines), f'line {line} column count')
        if raw.startswith('!'):
            continue
        if raw.startswith('*'):
            spines = reorganize(columns, spines)
            continue
        if raw.startswith('='):
            number = re.match(r'=+(\d+)', raw)
            if number:
                bar = int(number[1])
                bars[bar] = (line, min(t for _, t in spines))
            continue
        stamps = set()
        for col, (track, t) in enumerate(spines):
            value = columns[col]
            if value == '.':
                continue
            fields += 1
            stamps.add(t)
            notes = value.split()
            lengths = {duration(n) for n in notes}
            check(len(lengths) == 1, f'line {line} chord durations')
            length, = lengths
            for n in notes:
                p = pitch(n)
                events.append(dict(line=line, column=col, track=track, event=counts[track],
                                   measure=bar, t=t, d=length, pitch=p, midi=height(p) if p else None,
                                   tied='_' in n or ']' in n, continues='_' in n or '[' in n))
                counts[track] += 1
                atoms += 1
            spines[col] = track, t + length
        check(len(stamps) <= 1, f'line {line} onset mismatch')
    check(events and len(events) == sum(counts) == atoms and not spines, 'incomplete score')
    return events, bars, dict(tracks=len(counts), fields=fields, atoms=atoms)
