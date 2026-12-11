"""Summarize Lean findings and resolve their event indices against the import maps."""
import argparse
import csv
import hashlib
import json
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, groupby, pairwise
from operator import itemgetter
from pathlib import Path


DURATION = 'positive-equal-duration'
PARALLEL = 'parallel-perfect'
CROSSING = 'voice-crossing'
LEAP = 'upper-leap-over-fifth'
DISSONANCE = 'dissonance-treatment'
DENOMINATOR = {DURATION: 'durationChecks', PARALLEL: 'soundingTransitions',
               CROSSING: 'soundingSlices', LEAP: 'upperTransitions', DISSONANCE: 'soundingSlices'}
PROFILES = ('chorale', 'palestrina')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def fraction(pair):
    return Fraction(*pair)


class Piece:
    def __init__(self, corpus, entry):
        self.entry = entry
        location = load(corpus / entry['locations'])
        self.measures = location['measures']
        self.voices = location['voices']
        self.score = load(corpus / entry['score'])['voices']
        self.starts = []
        self.segments = []
        self.end = sum(fraction(m['duration']) for m in self.measures)
        number = entry['number']
        expected = ['Soprano', 'Alto', 'Tenor', 'Bass']
        if number == 150:
            expected = ['Soprano 1', 'Soprano 2', 'Alto', 'Tenor', 'Bass']
        self.roles = [v['name'] if number == 150 else v['name'].split()[0] for v in self.voices]
        check(location['number'] == number and self.roles == expected, f'R{number} layout')
        for v, (voice, events) in enumerate(zip(self.voices, self.score, strict=True)):
            check(voice['index'] == v, f'R{number} voice {v}')
            starts, segments = [], []
            cursor = 0
            for mapped, event in zip(voice['events'], events, strict=True):
                start = fraction(mapped['start'])
                check(cursor == start, 'event start')
                starts.append(start)
                pieces = []
                for seg in mapped['segments']:
                    measure = self.measures[seg['measureIndex']]
                    seg_start = fraction(measure['start']) + fraction(seg['offset'])
                    length = fraction(seg['duration'])
                    check(cursor == seg_start and length > 0, 'source segment interval')
                    pieces.append((cursor, cursor + length, seg))
                    cursor += length
                check(cursor - start == fraction(event['duration']), 'source event duration')
                segments.append(pieces)
            check(cursor == self.end and starts and starts[0] == 0, 'voice coverage')
            self.starts.append(starts)
            self.segments.append(segments)

    def event_at(self, voice, time):
        return bisect_right(self.starts[voice], time) - 1

    def segment_at(self, voice, event, time):
        for start, end, seg in self.segments[voice][event]:
            if start <= time < end:
                return seg
        raise ValueError(f"R{self.entry['number']:03} voice {voice} event {event} at {time}")

    def grid(self, cf, cp):
        # Reconstruct the observation grid from the importer's absolute source positions.
        times = sorted(set(self.starts[cf]) | set(self.starts[cp]))
        return {t: (self.event_at(cf, t), self.event_at(cp, t)) for t in times}

    def exposures(self, cf, cp, grid):
        events = list(grid.values())
        active = [self.score[cf][a]['pitch'] is not None and self.score[cp][b]['pitch'] is not None
                  for a, b in events]
        upper_notes = [e['pitch'] is not None for e in self.score[cp]]
        return {'eventChecks': len(self.starts[cf]) + len(self.starts[cp]), 'slices': len(grid),
                'soundingSlices': sum(active), 'soundingTransitions': sum(a and b for a, b in pairwise(active)),
                'upperTransitions': sum(a and b for a, b in pairwise(upper_notes))}

    def describe(self, voice, time):
        event = self.event_at(voice, time)
        seg = self.segment_at(voice, event, time)
        measure = self.measures[seg['measureIndex']]
        pitch = self.score[voice][event]['pitch']
        label = 'rest' if pitch is None else (pitch['letter'] + '#' * max(0, pitch['alter'])
                  + 'b' * max(0, -pitch['alter']) + str(pitch['octave']))
        return {'voice': self.voices[voice]['name'], 'partId': self.voices[voice]['partId'],
                'event': event, 'pitch': label, 'measureIndex': seg['measureIndex'], 'measure': measure['number'],
                'offsetAtTime': str(time - fraction(measure['start'])), 'segmentOffset': str(fraction(seg['offset'])),
                'segmentDuration': str(fraction(seg['duration'])), 'kind': seg['kind'],
                'noteIndex': seg.get('noteIndex'), 'ties': seg.get('ties', [])}


def raw_groups(raw):
    with raw.open(encoding='utf-8') as stream:
        for number, rows in groupby(map(json.loads, stream), key=itemgetter('number')):
            yield number, list(rows)


def signature(rows):
    data = [{k: v for k, v in row.items() if k != 'number'} for row in rows]
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).digest()


def analyze_pair(piece, row, metadata, distinct_leaps):
    cf, cp = row['cf'], row['cp']
    grid = piece.grid(cf, cp)
    exposures = piece.exposures(cf, cp, grid)
    check(exposures == row['exposure'], f'R{row["number"]} {cf}/{cp}: exposure mismatch')
    stats = Counter(exposures, pairs=1, durationChecks=exposures['eventChecks'] + 1)
    seen_rules = {}
    for profile in PROFILES:
        output = row[profile]
        weights = {r['name']: r['weight'] for r in output['rules']}
        check(len(weights) == len(output['rules']), 'duplicate rule name')
        check(metadata.setdefault(profile, weights) == weights, 'inconsistent profile')
        hard = soft = weighted = 0
        for rule in output['rules']:
            name, weight, hits = rule['name'], rule['weight'], rule['hits']
            check(name in DENOMINATOR, f'unknown rule denominator for {name}')
            if name in seen_rules:
                check(seen_rules[name] == hits, 'shared predicates disagree')
            else:
                seen_rules[name] = hits
                stats[name] = len(hits)
                stats['pairs/' + name] = int(bool(hits))
                for time, (low_event, high_event) in hits:
                    t = fraction(time)
                    check(grid[t] == (low_event, high_event), f'finding references wrong events at {t}')
                    piece.segment_at(cf, low_event, t)
                    piece.segment_at(cp, high_event, t)
                    if name == LEAP:
                        distinct_leaps.add((cp, high_event))
            if weight is None:
                hard += len(hits)
            else:
                soft += len(hits)
                weighted += weight * len(hits)
        check((hard, weighted) == (output['hard'], output['penalty']), 'Lean severity/penalty mismatch')
        stats.update({f'{profile}Hard': hard, f'{profile}Soft': soft, f'{profile}Penalty': weighted,
                      f'{profile}HardFreePairs': int(hard == 0)})
    crossed = {fraction(t) for t, _ in seen_rules[CROSSING]}
    stats['crossingRuns'] = sum(1 for hit, _ in groupby(t in crossed for t in grid) if hit)
    return stats


def write_csv(path, rows):
    with path.open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def summarize(corpus, manifest, raw, out):
    populations = {k: Counter() for k in ('catalog', 'source')}
    by_number, layouts, metadata, signatures = [], defaultdict(Counter), {}, {}
    for entry, (number, rows) in zip(manifest, raw_groups(raw), strict=True):
        check(number == entry['number'] == len(by_number) + 1, 'missing or out-of-order catalog number')
        piece = Piece(corpus, entry)
        expected = [(lower, upper) for upper, lower in combinations(range(len(piece.voices)), 2)]
        check([(r['cf'], r['cp']) for r in rows] == expected, 'missing or unordered pair')
        distinct_leaps, total = set(), Counter()
        for row in rows:
            stats = analyze_pair(piece, row, metadata, distinct_leaps)
            total.update(stats)
            cf, cp = row['cf'], row['cp']
            layouts[(piece.roles[cf], piece.roles[cp])].update(stats)
            if cf == cp + 1:  # Count each eligible upper line once, with its nearest lower staff.
                total['distinctUpperTransitions'] += stats['upperTransitions']
        total['distinctUpperLeaps'] = len(distinct_leaps)
        for name in DENOMINATOR:
            total['entries/' + name] = int(total[name] > 0)
        member = entry['source']['member']
        fingerprint = signature(rows)
        first, reference = signatures.setdefault(member, (number, fingerprint))
        check(fingerprint == reference, f'duplicate source results differ: {member}')
        if number == first:
            populations['source'].update(total)
        populations['catalog'].update(total)
        columns = ['pairs', 'eventChecks', 'durationChecks', 'slices', 'soundingSlices', 'soundingTransitions',
                   'upperTransitions', *DENOMINATOR, 'crossingRuns', 'distinctUpperLeaps', 'distinctUpperTransitions']
        columns += [profile + suffix for profile in PROFILES for suffix in ('Hard', 'Soft', 'Penalty', 'HardFreePairs')]
        by_number.append({'number': f'R{number:03}', 'bwv': entry['bwv'], 'member': member,
                          'firstNumberForMember': f'R{first:03}', **{k: total[k] for k in columns}})
    check(len(by_number) == 371 and len(signatures) == 350, 'unexpected catalog or source population')
    rules = []
    for population, stats in populations.items():
        for profile, weights in metadata.items():
            for rule, weight in weights.items():
                denom = DENOMINATOR[rule]
                rules.append({'population': population, 'profile': profile, 'rule': rule,
                              'severity': 'hard' if weight is None else 'soft', 'weight': weight,
                              'unit': denom, 'denominator': stats[denom], 'hard': stats[rule] if weight is None else 0,
                              'soft': stats[rule] if weight is not None else 0, 'weighted': (weight or 0) * stats[rule],
                              'affectedPairs': stats['pairs/' + rule], 'affectedEntries': stats['entries/' + rule]})
    pair_types = [{'cf': cf, 'cp': cp, **{k: stats[k] for k in ('pairs', 'slices', 'soundingSlices',
                   'soundingTransitions', 'upperTransitions', *DENOMINATOR)}} for (cf, cp), stats in sorted(layouts.items())]
    out.mkdir(parents=True, exist_ok=True)
    write_csv(out / 'by-number.csv', by_number)
    write_csv(out / 'rules.csv', rules)
    write_csv(out / 'by-voice-pair.csv', pair_types)
    for label, stats in populations.items():
        print(label, json.dumps(stats, sort_keys=True))


def locate(corpus, manifest, raw, args):
    number, cf, cp, time = args
    number, cf, cp, time = int(number.lstrip('R')), int(cf), int(cp), Fraction(time)
    for n, rows in raw_groups(raw):
        if n != number:
            continue
        piece = Piece(corpus, manifest[number - 1])
        row = next((r for r in rows if (r['cf'], r['cp']) == (cf, cp)), None)
        check(row is not None, 'pair absent')
        times = list(piece.grid(cf, cp))
        check(time in times, 'time absent from pair slice boundaries')
        i = times.index(time)
        matches = {profile: [rule['name'] for rule in row[profile]['rules']
                              if any(fraction(t) == time for t, _ in rule['hits'])] for profile in PROFILES}
        return {'number': number, 'bwv': piece.entry['bwv'], 'source': piece.entry['source'], 'cf': cf, 'cp': cp,
                'time': str(time), 'matches': matches, 'slices': [
                    {'time': str(t), 'voices': [piece.describe(v, t) for v in range(len(piece.voices))]}
                    for t in times[max(0, i - 1):i + 2]]}
    raise ValueError('number absent')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path, help='import directory containing manifest.json')
    parser.add_argument('raw', type=Path, help='JSONL written by Audit.lean')
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--out', type=Path, help='directory for the three summary tables')
    mode.add_argument('--locate', nargs=4, metavar=('RNNN', 'CF_INDEX', 'CP_INDEX', 'TIME'))
    args = parser.parse_args()
    manifest = load(args.corpus / 'manifest.json')['entries']
    if args.locate:
        print(json.dumps(locate(args.corpus, manifest, args.raw, args.locate), ensure_ascii=False, indent=2))
    else:
        summarize(args.corpus, manifest, args.raw, args.out)


if __name__ == '__main__':
    main()
