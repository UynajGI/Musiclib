"""四声部比较，独立导入固定 wheel 中的 **kern，复用 Audit.lean 的双声部检查。"""
import argparse
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

from audit_report import DENOMINATOR, PROFILES, check, load, raw_groups
from import_chorales import SHA256
from kern import parse


def vocal_parts(text):
    raw = text.splitlines()
    header = next((line for line in raw if line.startswith('**')), '')
    fields = header.split('\t')
    selected = [i for i, name in enumerate(fields) if name == '**kern']
    check(len(selected) == 4, f'tracks={len(selected)}')
    projected = []
    for n, line in enumerate(raw, 1):
        if line.startswith('!!') or not line.strip():
            projected.append(line)
            continue
        tokens = line.split('\t')
        check(len(tokens) == len(fields), f'line {n} spine count')
        projected.append('\t'.join(tokens[i] for i in selected))
    return '\n'.join(projected)


def convert(text):
    data = vocal_parts(text)
    rows, _, stats = parse(data)
    check(stats['fields'] == stats['atoms'], 'polyphonic staff')
    lines, locations, totals = [], [], []
    for track in reversed(range(4)):
        events, indices = [], []
        cursor, open_tie = Fraction(0), False
        for n in (e for e in rows if e['track'] == track):
            check(n['t'] == cursor and n['tied'] == open_tie, f"line {n['line']} start or tie")
            length = n['d']
            if open_tie:
                check(events[-1]['pitch'] == n['pitch'] and n['pitch'] is not None,
                      f"line {n['line']} tie pitch")
                length += Fraction(*events.pop()['duration'])
                indices[-1].append(n['line'])
            else:
                indices.append([n['line']])
            events.append(dict(pitch=n['pitch'], duration=[length.numerator, length.denominator]))
            cursor += n['d']
            open_tie = n['continues']
        check(not open_tie and events, 'end of voice')
        lines.append(events)
        locations.append(indices)
        totals.append(cursor)
    check(len(set(totals)) == 1, f'voice durations {totals}')
    check(sum(len(refs) for voice in locations for refs in voice) == stats['atoms'], 'missing segment')
    return dict(version=1, voices=lines), locations


def extract(path, out):
    with path.open('rb') as f:
        check(hashlib.file_digest(f, 'sha256').hexdigest() == SHA256, 'wheel digest')
    out.mkdir(parents=True, exist_ok=False)
    accepted, excluded, sources = [], {}, {}
    with ZipFile(path) as wheel:
        members = sorted(n for n in wheel.namelist() if n.startswith('music21/corpus/palestrina/')
                         and n.lower().endswith('.krn'))
        for member in members:
            raw = wheel.read(member)
            digest = hashlib.sha256(raw).hexdigest()
            try:
                text = '\n'.join(line.decode('latin1' if line.startswith(b'!!!ASW') else 'utf-8-sig')
                                 for line in raw.splitlines())
                score, rows = convert(text)
                normalized = hashlib.sha256(json.dumps(score, sort_keys=True).encode()).hexdigest()
                check(normalized not in sources, 'duplicate ' + sources.get(normalized, ''))
            except ValueError as exc:
                excluded[member] = str(exc)
                continue
            sources[normalized] = member
            n = len(accepted) + 1
            accepted.append(dict(number=n, member=member, sha256=digest, segments=rows))
            (out / f'R{n:03}.json').write_text(json.dumps(score), encoding='utf-8')
    check(len(accepted) + len(excluded) == len(members), 'inventory')
    (out / 'inventory.json').write_text(json.dumps(dict(accepted=accepted, excluded=excluded), indent=2),
                                         encoding='utf-8')
    print(len(accepted))
    check(accepted, 'no four-part sources')


def distribution(rows):
    exposure, hits = Counter(), Counter()
    works = 0
    for number, pairs in rows:
        check([(r['cp'], r['cf']) for r in pairs] == list(combinations(range(4), 2)), f'pairs {number}')
        works += 1
        for pair in pairs:
            exposure.update(pair['exposure'])
            exposure['durationChecks'] += pair['exposure']['eventChecks'] + 1
            for profile in PROFILES:
                for rule in pair[profile]['rules']:
                    hits[profile, rule['name']] += len(rule['hits'])
    rates = {}
    for (profile, name), count in hits.items():
        n = exposure[DENOMINATOR[name]]
        check(n > 0 and count <= n, f'{profile} {name} denominator')
        rates[f'{profile}/{name}'] = dict(hits=count, denominator=n, rate=count / n)
    return dict(works=works, pairs=6 * works, rates=rates)


def compare(folder, bach, audit, other):
    sources = {}
    for row in load(bach / 'manifest.json')['entries']:
        if row['number'] != 150:
            sources.setdefault(row['source']['member'], row['number'])
    sample = distribution((n, pairs) for n, pairs in raw_groups(audit) if n in sources.values())
    check(len(sources) == sample['works'] == 349, 'Bach SATB inventory')
    inventory = load(folder / 'inventory.json')
    def checked():
        for item, (n, rows) in zip(inventory['accepted'], raw_groups(other), strict=True):
            check(item['number'] == n, 'mass number')
            yield n, rows
    masses = distribution(checked())
    print(json.dumps(dict(Bach=sample, Palestrina=masses, excluded=len(inventory['excluded']))))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('folder', type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument('--wheel', type=Path)
    mode.add_argument('--compare', type=Path, nargs=3, metavar=('BACH', 'RAW', 'OTHER'))
    opts = cli.parse_args()
    if opts.wheel:
        extract(opts.wheel, opts.folder)
    else:
        compare(opts.folder, *opts.compare)
