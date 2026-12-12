"""逐行核对 Shour 的音程记录与 DaMuSc 甘美兰乐器调律。"""
import argparse
import csv
import hashlib
import io
import json
from collections import Counter
from itertools import accumulate
from pathlib import Path

from audit_report import check
from saraga import digest
from world import json_file


SHOUR = '44f378b955cf755f8fed89cbff29a52b97054e4b'
DAMUSC = '9a4589b99d229691fbefd99b4174e39814789a16'
SONGS = ('Daramad (1)', 'Panjehsheri', 'Kereshmeh', 'Rahab', 'Ouj', 'Molla Nazi',
         'Naghmehye avval', 'Naghmehye Dovvom', 'Zirkeshe Salmak', 'Salmak')
PITCH = 'Pitch / microtone style'
MIDI = 'MIDI note number'
SHOUR_DIGEST = '8e1efb45a134bd511948a36bf4023982f104c167cafbbf0c6f5460c52c3322de'
TABLES = {'measured_scales.csv': 'b697a951f603283eb876a72efda308380c96a8be33cb738bfd79a053b3f4f755',
          'sources.csv': 'eefe4598a5d73c07066a6f85736c25fed22b16bfde55f1e9390c005d3aaf2b4d'}


def csv_rows(data):
    return csv.DictReader(io.StringIO(data.decode('utf-8-sig'), newline=''))


def shour_inputs(directory):
    files = {f'shour{i:02}.csv': (directory / f'shour{i:02}.csv').read_bytes() for i in range(1, 11)}
    check(digest(files) == SHOUR_DIGEST, 'Shour source digest')
    return files


def shour_piece(index, raw):
    rows = csv_rows(raw)
    check({PITCH, 'Length', MIDI, 'Intervals', 'Bend'} <= set(rows.fieldnames), f'{index} headers')
    stack, pairs, orphans, differences = [], [], [], []
    counts = Counter(notes=0, empty=0, unnamed=0, missingMidi=0, missingBend=0, missingInterval=0,
                     opening=0, closing=0, compared=0, equal=0)
    issues, markers = [], []
    previous = None
    for row in rows:
        line = rows.line_num
        check(None not in row and None not in row.values(), f'{index} line {line} columns')
        pitch = row[PITCH].strip()
        if pitch in ('[', ']'):
            previous = None
            markers.append(dict(line=line, symbol=pitch, depth=len(stack)))
            if pitch == '[':
                counts['opening'] += 1
                stack.append(line)
                continue
            counts['closing'] += 1
            if stack:
                pairs.append([stack.pop(), line])
            else:
                orphans.append(dict(line=line, symbol=pitch))
            continue
        if not pitch:
            kind = 'unnamed' if any(s.strip() for s in row.values()) else 'empty'
            counts[kind] += 1
            issues.append(dict(line=line, kind=kind))
            continue
        counts['notes'] += 1
        missing = [k for k in (MIDI, 'Intervals', 'Bend', 'Length') if not row[k].strip()]
        if missing:
            issues.append(dict(line=line, kind='missing', fields=missing))
        counts.update(missingMidi=int(MIDI in missing), missingInterval=int('Intervals' in missing),
                      missingBend=int('Bend' in missing))
        if MIDI in missing:
            previous = None
            continue
        value = 2*int(row[MIDI]) + int(pitch in ('Ak', 'Dk'))
        if previous is not None and 'Intervals' not in missing:
            prior, height = previous
            reported = int(row['Intervals'])
            computed = value-height
            counts['compared'] += 1
            counts['equal'] += int(reported == computed)
            if reported != computed:
                differences.append(dict(previous=prior, line=line, computed=computed, reported=reported))
        previous = line, value
    orphans.extend(dict(line=n, symbol='[') for n in stack)
    return dict(source=f'{index:02} - {SONGS[index-1]}.csv', index=index, columns=rows.fieldnames,
                sha256=hashlib.sha256(raw).hexdigest(), counts=counts, markers=markers, pairs=pairs,
                unpaired=orphans, issues=issues, differences=differences)


def shour(directory):
    files = shour_inputs(directory)
    pieces = [shour_piece(i, raw) for i, raw in enumerate(files.values(), 1)]
    counts = sum((p['counts'] for p in pieces), Counter())
    check(counts == dict(notes=1627, empty=121, unnamed=6, missingMidi=4, missingBend=790, missingInterval=14,
                         opening=77, closing=77, compared=1552, equal=1548), f'Shour counts {counts}')
    unpaired = [(p['index'], m['line'], m['symbol']) for p in pieces for m in p['unpaired']]
    check(unpaired == [(6, 145, ']'), (10, 2, '[')], f'Shour unmatched {unpaired}')
    differences = [(p['index'], r['line'], r['computed'], r['reported']) for p in pieces for r in p['differences']]
    check(differences == [(5, 122, -4, 0), (6, 98, -3, -6), (7, 242, 3, 4), (7, 244, -3, -4)],
          f'Shour intervals {differences}')
    return dict(commit=SHOUR, sha256=SHOUR_DIGEST, counts=counts, pieces=pieces)


def damusc_inputs(directory):
    tables = {}
    for file, digest_value in TABLES.items():
        raw = (directory / file).read_bytes()
        check(hashlib.sha256(raw).hexdigest() == digest_value, f'{file} digest')
        rows = csv_rows(raw)
        tables[file] = [dict(line=rows.line_num, **r) for r in rows]
    return tables


def gamelan(row, refs):
    identifier = row['MeasuredID']
    ref = row['RefID']
    check(ref in refs, f'{identifier} RefID {ref}')
    source = refs[ref]
    check(row['Measured_type'] == 'Instrument' and row['Octave_modified'] == 'N', f'{identifier} measurement')
    gaps = [int(x) for x in row['Intervals'].split(';')]
    points = list(accumulate(gaps, initial=0))
    step = {5: 240, 7: 171}.get(len(gaps))
    offsets = None if step is None else [c-i*step for i, c in enumerate(points[:-1])]
    fields = {k: row[k] for k in ('line', 'MeasuredID', 'Name', 'Intervals', 'Tonic', 'Variants', 'RefID',
              'Instrument', 'Inst_type', 'Reduced_scale', 'Octave_modified', 'Measured_type', 'Reference')}
    return dict(**fields, source={k: source[k] for k in ('line', 'Authors', 'Year', 'Title')},
                gaps=gaps, cumulative=points, total=points[-1], grid=step, offsets=offsets)


def damusc(directory):
    tables = damusc_inputs(directory)
    scales, sources = tables['measured_scales.csv'], tables['sources.csv']
    refs = {r['RefID']: r for r in sources}
    check(len(sources) == len(refs) == 60 and len(scales) == 434, 'DaMuSc coverage')
    selected = [gamelan(r, refs) for r in scales if r['Culture'] == 'Gamelan']
    by_id = {r['MeasuredID']: r for r in selected}
    sources_used = sorted({r['RefID'] for r in selected})
    lengths = Counter(len(r['gaps']) for r in selected)
    reduced = Counter(r['Reduced_scale'] for r in selected)
    check(len(selected) == len(by_id) == 68 and len(sources_used) == 7 and reduced == {'Y': 55, 'N': 13},
          'Gamelan sample')
    check(lengths == {4: 1, 5: 35, 7: 26, 9: 2, 17: 2, 24: 1, 25: 1}, f'interval counts {lengths}')
    for key, gaps, offsets in [('M0404', [228, 256, 244, 232, 240], [0, -12, 4, 8, 0]),
                               ('M0408', [137, 309, 129, 112, 133, 278, 102], [0, -34, 104, 62, 3, -35, 72])]:
        record = by_id[key]
        check(record['RefID'] == '3' and record['source']['Title'] == 'On the Musical Scales of Various Nations'
              and record['gaps'] == gaps and record['offsets'] == offsets, f'{key} Ellis')
    return dict(commit=DAMUSC, sha256=TABLES, records=len(scales), sources=len(refs),
                references=sources_used, reduced=reduced, lengths=lengths, scales=selected)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sources', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    persian, measured = shour(args.sources), damusc(args.sources)
    args.output.mkdir()
    json_file(args.output / 'shour.json', persian)
    json_file(args.output / 'damusc.json', measured)
    print(persian['counts'], measured['lengths'])
