"""按原行、列与声部导入 Open Hymnal 中固定的四份普雷托里乌斯和声谱。"""
import argparse
import hashlib
import json
import re
from bisect import bisect_right
from fractions import Fraction
from itertools import accumulate, pairwise
from pathlib import Path

from audit_report import check, load, raw_groups
from masses import distribution


SOURCES = [
    ('Dear_Christians_One_And_All_Rejoice', 'Es_ist_Gewisslich_an_der_Zeit', 'G',
     '925c512f70a307e4b0ce7d31f5ce098d82b08e638dfc146ceaf281ccc55ba9ce'),
    ('If_God_Had_Not_Been_On_Our_Side', 'Waer_Gott_nicht_mit_ans_Diese_Zeit_1524', 'A',
     '482f7dd09df237c4791c99637941cfa8f02f0cea6e6726501dfc6a07bafd9cfb'),
    ('In_Peace_And_Joy_I_Now_Depart', 'Mit_Fried_Und_Freud_ich_Far_Dahin', 'C',
     'bc9824b1125cedd4e42fb29a51d0f840c0d307fab5fac10aafd3d7b5fce803f3'),
    ('The_Mouth_of_Fools_Doth_God_Confess', 'Es_spricht_der_Unweisen_Mund', 'G',
     'e5da42c36d61b865b7fbc794a9c82f4a325560cf79773a1dc55c7db043613c1f')]
VOICES = ('S1V1', 'S1V2', 'S2V1', 'S2V2')
VOICE = re.compile(r'^\s*\[V:\s*(\w+)\]')
NOTE = re.compile(r"([=_^]?)([A-Ga-gzx])([,']*)(\d*)(/\d+|/+)?(-?)")
MARK = re.compile(r'\s+|[()]|!(?:sintro|eintro)!|\[Q:[^\]]+\]')


def voice(rows, key):
    sharps = {'C': '', 'G': 'F', 'A': 'FCG'}[key]
    events, origins, bars = [], [], []
    t, tied, accidental = Fraction(0), False, {}
    for line, text, start in rows:
        i = start
        while i < len(text):
            if text[i] == '%':
                break
            mark = MARK.match(text, i)
            if mark:
                i = mark.end()
                continue
            if text[i] == '|':
                bars.append(str(t))
                accidental.clear()
                i += 2 if text.startswith(('|]', '||'), i) else 1
                continue
            token = NOTE.match(text, i)
            check(token is not None, f'ABC {line}:{i+1} {text[i:i+18]}')
            sign, name, octaves, num, den, tie = token.groups()
            divisor = int(den[1:]) if den and den[-1].isdigit() else 2 ** len(den or '')
            length = Fraction(int(num or 1), divisor)
            check(length > 0, 'nonpositive length')
            pitch = None
            if name not in ('z', 'x'):
                letter = name.upper()
                octave = 4 + name.islower() + octaves.count("'") - octaves.count(',')
                if sign:
                    accidental[letter] = {'^': 1, '_': -1, '=': 0}[sign]
                alter = accidental.get(letter, int(letter in sharps))
                if tied and not sign:
                    alter = events[-1]['pitch']['alter']
                pitch = dict(letter=letter, octave=octave, alter=alter)
            check(pitch or not (sign or octaves or tie or tied), f'ABC rest {line}:{i+1}')
            part = dict(line=line, column=i + 1, start=str(t), duration=str(length), measure=len(bars))
            t += length
            if tied:
                prior = events.pop()
                check(prior['pitch'] == pitch, f'ABC tie {line}:{i+1}')
                length += Fraction(*prior['duration'])
                origins[-1].append(part)
            else:
                origins.append([part])
            events.append(dict(pitch=pitch, duration=[length.numerator, length.denominator]))
            tied = bool(tie)
            i = token.end()
    check(not tied and bars and bars[-1] == str(t), 'incomplete ABC voice')
    return events, origins, bars


def source(root, spec):
    name, tune, expected, digest = spec
    file = Path('Complete') / name / f'{name}-{tune}.abc'
    data = (root / file).read_bytes()
    check(hashlib.sha256(data).hexdigest() == digest, str(file))
    text = data.decode('latin1')
    for field in (r'M:\s*4/4', r'L:\s*1/4', r'K:\s*' + expected + r'\b'):
        check(re.search('^' + field, text, re.M), field)
    check('public domain' in text.lower() and 'praetorius' in text.lower(), 'attribution')
    info = dict(member=file.as_posix(), key=expected, sha256=digest)
    if spec == SOURCES[0]:
        check('[B,2D2]' in text and '[G,,2G,2]' in text, 'missing chord control')
        return {**info, 'excluded': 'chords on one staff'}, None
    rows = {name: [] for name in VOICES}
    for n, line in enumerate(text.splitlines(), 1):
        match = VOICE.match(line)
        if match:
            rows[match[1]].append((n, line, match.end()))
        elif line.strip() and not line.lstrip().startswith('%'):
            check(re.match(r'^\s*[A-Za-z+]:', line), f'unparsed ABC line {n}')
    check(all(rows.values()), 'missing voice')
    voices, refs, bars = zip(*(voice(rows[v], expected) for v in VOICES), strict=True)
    check(all(b == bars[0] for b in bars), f'{file} bar mismatch {bars}')
    return {**info, 'bars': bars[0], 'segments': refs}, dict(version=1, voices=voices)


def extract(root, folder):
    records = [source(root, spec) for spec in SOURCES]
    expected = [(18, [64, 66, 64, 64]), (13, [51, 50, 48, 51]), (18, [60, 59, 60, 62])]
    for (info, _), (measures, counts) in zip(records[1:], expected, strict=True):
        check(len(info['bars']) == measures and info['bars'][-1] == str(4 * measures), 'ABC extent')
        check([sum(map(len, v)) for v in info['segments']] == counts, 'ABC segment counts')
    folder.mkdir(parents=True, exist_ok=False)
    for i, (info, score) in enumerate(records):
        if score is None:
            continue
        info['number'] = i
        (folder / f'R{i:03}.json').write_text(json.dumps(score), encoding='utf-8')
    (folder / 'inventory.json').write_text(json.dumps([i for i, _ in records], indent=2), encoding='utf-8')


def exposures(voices, cf, cp):
    lower, upper = voices[cf], voices[cp]
    starts = [list(accumulate((Fraction(*e['duration']) for e in v), initial=0))[:-1]
              for v in (lower, upper)]
    times = sorted(set().union(*starts))
    active = [all(v[bisect_right(s, t) - 1]['pitch'] is not None
                  for v, s in zip((lower, upper), starts, strict=True)) for t in times]
    return dict(eventChecks=len(lower) + len(upper), slices=len(times), soundingSlices=sum(active),
                soundingTransitions=sum(a and b for a, b in pairwise(active)),
                upperTransitions=sum(a['pitch'] is not None and b['pitch'] is not None
                                     for a, b in pairwise(upper)))


def compare(folder, bach, audit, other):
    selected = {}
    for entry in load(bach / 'manifest.json')['entries']:
        if entry['number'] == 150:
            continue
        if all(m['meter'] == [4, 4] for m in load(bach / entry['locations'])['measures']):
            selected.setdefault(entry['source']['member'], entry['number'])
    sample = distribution((n, rows) for n, rows in raw_groups(audit) if n in selected.values())
    check(sample['works'] == len(selected) > 0, 'Bach hymn inventory')
    groups = list(raw_groups(other))
    check([n for n, _ in groups] == [1, 2, 3], 'Praetorius inventory')
    for n, rows in groups:
        voices = load(folder / f'R{n:03}.json')['voices']
        for row in rows:
            check(row['exposure'] == exposures(voices, row['cf'], row['cp']), f'ABC denominators {n}')
    hymns = distribution(groups)
    check((sample['works'], hymns['works']) == (309, 3), 'hymns')
    for name, rate_a, rate_b in [
            ('positive-equal-duration', (0, 217461), (0, 2112)),
            ('parallel-perfect', (55, 124791), (1, 937)),
            ('voice-crossing', (581, 127716), (1, 1032)),
            ('upper-leap-over-fifth', (764, 98125), (3, 880)),
            ('dissonance-treatment', (28585, 127716), (128, 1032))]:
        for study, target in [(sample, rate_a), (hymns, rate_b)]:
            rates = [r for k, r in study['rates'].items() if k.split('/')[1] == name]
            check(rates and all((r['hits'], r['denominator']) == target for r in rates), name)
    print(json.dumps(dict(Bach=sample, Praetorius=hymns, excluded=1)))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('folder', type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument('--source', type=Path)
    mode.add_argument('--compare', type=Path, nargs=3, metavar=('BACH', 'RAW', 'OTHER'))
    args = cli.parse_args()
    if args.source:
        extract(args.source, args.folder)
    else:
        compare(args.folder, *args.compare)
