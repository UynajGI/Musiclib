"""复核定旋律适用性和每条对位命中的纵向音响，导出单曲 Lean 乐谱。"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import permutations
from pathlib import Path

from audit_report import PROFILES, Piece, check, load, raw_groups


CHORDS = {'major': {0, 4, 7}, 'minor': {0, 3, 7}, 'diminished': {0, 3, 6},
          'augmented': {0, 4, 8}, 'dominant7': {0, 4, 7, 10}, 'minor7': {0, 3, 7, 10},
          'major7': {0, 4, 7, 11}, 'halfDiminished7': {0, 3, 6, 10}}
NATURAL = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)


def height(p):
    return 12 * (p['octave'] + 1) + NATURAL[p['letter']] + p['alter']


def sonorities(pitches):
    pcs = {x % 12 for x in pitches if x is not None}
    return [(root, kind) for root in sorted(pcs) for kind, form in CHORDS.items()
            if {(x - root) % 12 for x in pcs} == form]


def cadence(before, now):
    if not before or not now or None in (before[0], before[-1], now[0], now[-1]):
        return 'unknown'
    tonic = now[-1] % 12
    dominant = (tonic + 7) % 12
    if before[-1] % 12 != dominant or now[0] % 12 != tonic:
        return 'unknown'
    if (before[0] - tonic) % 12 not in (2, 11):
        return 'unknown'
    if not any((dominant, k) in sonorities(before) for k in ('major', 'dominant7')):
        return 'unknown'
    if not any((tonic, k) in sonorities(now) for k in ('major', 'minor')):
        return 'unknown'
    return {'type': 'V-I candidate', 'tonic': tonic}


def vertical(piece, t):
    notes = [v[piece.event_at(i, t)]['pitch'] for i, v in enumerate(piece.score)]
    return [height(p) if p is not None else None for p in notes]


def harmony(piece, t, prev):
    before = vertical(piece, prev) if prev is not None else []
    now = vertical(piece, t)
    voices = [piece.describe(i, t) for i in range(len(now))]
    return dict(voices=voices, bass=voices[-1], pitches=now,
                lowest=min((x for x in now if x is not None), default=None),
                chords=sonorities(now) or 'unknown', previousTime=str(prev) if before else None,
                previousPitches=before, cadence=cadence(before, now))


def profile_hits(rows, profile, *, soft):
    for row in rows:
        total = 0
        for rule in row[profile]['rules']:
            weight = rule['weight']
            if (weight is not None) != soft:
                continue
            total += len(rule['hits']) * (weight if soft else 1)
            for stamp, indices in rule['hits']:
                yield row, rule, Fraction(*stamp), indices
        check(total == row[profile]['penalty' if soft else 'hard'], 'Lean finding total')


def profile_events(piece, rows, profile, *, soft):
    times = sorted(set().union(*piece.starts))
    previous = dict(zip(times, [None, *times[:-1]], strict=True))
    frames = {}
    for row, rule, t, indices in profile_hits(rows, profile, soft=soft):
        cf, cp = row['cf'], row['cp']
        if t not in frames:
            frames[t] = harmony(piece, t, previous[t])
        frame = frames[t]
        check([frame['voices'][i]['event'] for i in (cf, cp)] == indices, 'finding indices')
        event = dict(number=row['number'], rule=rule['name'], time=str(t), cf=cf, cp=cp, **frame)
        if soft:
            event.update(profile=profile, weight=rule['weight'])
        yield event


def hard_events(piece, rows):
    return profile_events(piece, rows, 'palestrina', soft=False)


def eligible(events):
    return bool(events) and all(e['pitch'] is not None and Fraction(*e['duration']) > 0 and
                                e['duration'] == events[0]['duration'] for e in events)


def species(corpus, entries, raw):
    stats = [Counter() for _ in range(5)]
    qualifying = set()
    total = tested = 0
    for entry, (number, rows) in zip(entries, raw_groups(raw), strict=True):
        check(entry['number'] == number, 'species piece number')
        score = load(corpus / entry['score'])['voices']
        want = list(permutations(range(len(score)), 2))
        check([(r['cf'], r['cp']) for r in rows] == want, 'directed pairs')
        for row in rows:
            total += 1
            cf = row['cf']
            applies = eligible(score[cf])
            check(applies == row['eligible'], 'cantus eligibility')
            check(len(row['runs']) == (5 if applies else 0), 'number of species')
            if not applies:
                continue
            qualifying.add((number, cf))
            tested += 1
            for summary, result in zip(stats, row['runs'], strict=True):
                hard = sum(len(r['hits']) for r in result['rules'] if r['weight'] is None)
                soft = sum((r['weight'] or 0) * len(r['hits']) for r in result['rules'])
                check((hard, soft) == (result['hard'], result['penalty']), 'species penalty')
                check(all(not r['hits'] for r in result['rules'] if r['name'] == 'cantus-bars'),
                      'eligible cantus rejected by Lean')
                summary.update(rejected=int(hard > 0), accepted=int(hard == 0), hard=hard, penalty=soft)
    check((total, tested) == (4460, 9), 'species denominator')
    check(qualifying == {(19, 0), (154, 0), (189, 0)}, 'cantus sources')
    return dict(directed=total, inapplicable=total-tested, applicable=tested,
                cantus=sorted(qualifying), species=stats)


def lean_event(event):
    n, d = event['duration']
    check(type(n) is int and type(d) is int and n > 0 and d > 0, 'invalid duration')
    duration = f'(NNRat.divNat {n} {d})'
    p = event['pitch']
    if p is None:
        return f'.rest {duration}'
    check(p['letter'] in NATURAL and type(p['alter']) is int and type(p['octave']) is int,
          'invalid pitch')
    return f".note ⟨.{p['letter']},{p['alter']},{p['octave']}⟩ {duration}"


def export(corpus, entry, output):
    tag = f"R{entry['number']:03}"
    score = load(corpus / entry['score'])['voices']
    voices = ['  ⟨[\n    ' + ',\n    '.join(map(lean_event, line)) + ']⟩' for line in score]
    text = ('import Services.IO.ScoreData\nopen Lean Musiclib.Core Musiclib.ScoreIO\n\n'
            'set_option maxRecDepth 8192 in\nset_option maxHeartbeats 5000000 in\n'
            f'def {tag} : Score := ⟨[\n' + ',\n'.join(voices) + ']⟩\n\n'
            'def main (args : List String) : IO Unit := do\n'
            '  let [file] := args | throw <| IO.userError "expected one JSON score"\n'
            '  let .ok raw := Json.parse (← IO.FS.readFile file) | throw <| IO.userError "invalid"\n'
            f'  unless toJson (ScoreData.encode {tag}) == raw do\n'
            '    throw <| IO.userError "different score"\n')
    (output / (tag + '.lean')).write_text(text, encoding='utf-8')


def write_soft_events(piece, rows, stream, totals):
    for profile in PROFILES:
        for event in profile_events(piece, rows, profile, soft=True):
            stream.write(json.dumps(event) + '\n')
            totals[profile].update(events=1, penalty=event['weight'],
                                   unknownChords=int(event['chords'] == 'unknown'),
                                   candidates=int(event['cadence'] != 'unknown'))


def report(corpus, raw, fux, output, number):
    entries = load(corpus / 'manifest.json')['entries']
    check([e['number'] for e in entries] == list(range(1, 372)), 'incomplete manifest')
    output.mkdir(parents=True, exist_ok=False)
    stats = species(corpus, entries, fux)
    events = []
    soft = {name: Counter() for name in PROFILES}
    with (output / 'soft-events.jsonl').open('w', encoding='utf-8') as stream:
        for entry, (n, rows) in zip(entries, raw_groups(raw), strict=True):
            check(n == entry['number'], 'audit piece number')
            check(not any(row['chorale']['hard'] for row in rows), 'unexpected chorale hard hit')
            if number is None or n == number:
                export(corpus, entry, output)
            piece = Piece(corpus, entry)
            events.extend(hard_events(piece, rows))
            write_soft_events(piece, rows, stream, soft)
    check(len(events) == 59, 'unexpected hard event count')
    stats.update(hardEvents=len(events), unknownChords=sum(e['chords'] == 'unknown' for e in events),
                 candidates=sum(e['cadence'] != 'unknown' for e in events),
                 softEvents=sum(s['events'] for s in soft.values()), soft=soft)
    (output / 'hard-events.jsonl').write_text(''.join(json.dumps(e) + '\n' for e in events),
                                                encoding='utf-8')
    (output / 'summary.json').write_text(json.dumps(stats, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(stats))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('corpus', 'raw', 'fux', 'out'):
        parser.add_argument('--' + key, required=True, type=Path)
    parser.add_argument('--number', type=int, choices=range(1, 372), metavar='1..371')
    opts = parser.parse_args()
    report(opts.corpus, opts.raw, opts.fux, opts.out, opts.number)
