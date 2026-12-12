"""重算已发表的三张统计表，并把六处对位例子定位到原谱。"""
import argparse
import csv
import io
import os
import sqlite3
import sys
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from pathlib import Path

import audit_report as audit
import boundaries
import details


CORPUS = os.environ.get('MUSICLIB_CHORALES')
RAW = os.environ.get('MUSICLIB_AUDIT')
DETAIL = os.environ.get('MUSICLIB_DETAIL')
HERE = Path(__file__).resolve().parent


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (CORPUS and RAW):
            raise unittest.SkipTest('provide --corpus and --raw for the full audit')
        cls.corpus = Path(CORPUS)
        cls.raw = Path(RAW)
        cls.entries = audit.load(cls.corpus / 'manifest.json')['entries']

    def test_detail_exports(self):
        if not DETAIL:
            self.skipTest('provide --detail for species results and single scores')
        out = Path(DETAIL)
        stats = audit.load(out / 'summary.json')
        self.assertEqual((stats['directed'], stats['inapplicable'], stats['applicable']),
                         (4460, 4451, 9))
        self.assertEqual(stats['cantus'], [[19, 0], [154, 0], [189, 0]])
        self.assertEqual(stats['species'], [
            dict(accepted=0, rejected=9, hard=count, penalty=6)
            for count in (234, 329, 385, 397, 82)])
        self.assertEqual((stats['hardEvents'], stats['unknownChords'], stats['candidates']),
                         (59, 26, 0))
        self.assertEqual(len(list(out.glob('R???.lean'))), 371)
        events = [audit.json.loads(s) for s in (out / 'hard-events.jsonl').read_text(
            encoding='utf-8').splitlines()]
        self.assertEqual(len(events), 59)
        hit, = (e for e in events if (e['number'], e['cf'], e['cp'], e['time']) == (3, 3, 2, '24'))
        self.assertEqual(hit['bass']['pitch'], 'E3')
        self.assertEqual(hit['voices'][2]['pitch'], 'B3')
        self.assertEqual(hit['chords'], [[4, 'minor']])
        inverted = [e for e in events if (e['number'], e['time']) == (4, '37')]
        self.assertEqual({e['lowest'] % 12 for e in inverted}, {10})
        for e in inverted:
            self.assertEqual(e['chords'], [[6, 'major']])
        unmatched = [e for e in events if (e['number'], e['time']) == (8, '11/2')]
        self.assertTrue(unmatched)
        for e in unmatched:
            self.assertEqual(e['chords'], 'unknown')
        self.assertEqual(sum(e['chords'] == 'unknown' for e in events), 26)
        self.assertEqual(sum(bool(e['chords']) and e['chords'] != 'unknown' for e in events), 33)
        for e in events:
            piece = audit.Piece(self.corpus, self.entries[e['number'] - 1])
            t = audit.Fraction(e['time'])
            self.assertEqual(e['voices'], [piece.describe(i, t) for i in range(len(piece.score))])
            self.assertEqual(e['bass'], e['voices'][-1])
            self.assertEqual(e['cadence'], 'unknown')

    def check_soft_frame(self, piece, e, times):
        t = audit.Fraction(e['time'])
        prev = max((x for x in times if x < t), default=None)
        self.assertEqual(e['previousTime'], str(prev) if prev is not None else None)
        before = details.vertical(piece, prev) if prev is not None else []
        now = details.vertical(piece, t)
        self.assertEqual(e['previousPitches'], before)
        self.assertEqual(e['pitches'], now)
        self.assertEqual(e['lowest'], min(x for x in now if x is not None))
        self.assertEqual(e['voices'], [piece.describe(i, t) for i in range(len(now))])
        self.assertEqual(e['bass'], e['voices'][-1])
        self.assertEqual(e['chords'], [list(c) for c in details.sonorities(now)] or 'unknown')
        self.assertEqual(e['cadence'], details.cadence(before, now))

    def test_soft_events(self):
        if not DETAIL:
            self.skipTest('provide --detail for soft findings')
        out = Path(DETAIL)
        stats = audit.load(out / 'summary.json')
        self.assertEqual(stats['softEvents'], 37061)
        totals = {name: Counter() for name in audit.PROFILES}
        counts = Counter()
        exported = audit.raw_groups(out / 'soft-events.jsonl')
        for (number, rows), (n, events) in zip(audit.raw_groups(self.raw), exported, strict=True):
            self.assertEqual(number, n)
            piece = audit.Piece(self.corpus, self.entries[n - 1])
            times = {t for line in piece.starts for t in line}
            expected = Counter(
                (name, rule['name'], rule['weight'], row['cf'], row['cp'],
                 str(audit.fraction(time)), *indices)
                for row in rows for name in audit.PROFILES for rule in row[name]['rules']
                if rule['weight'] is not None for time, indices in rule['hits'])
            observed = Counter()
            for e in events:
                self.check_soft_frame(piece, e, times)
                profile, rule, weight = e['profile'], e['rule'], e['weight']
                cf, cp = e['cf'], e['cp']
                low, high = (e['voices'][i]['event'] for i in (cf, cp))
                observed[profile, rule, weight, cf, cp, e['time'], low, high] += 1
                counts[profile, rule, weight] += 1
                totals[profile].update(events=1, penalty=weight,
                                       unknownChords=int(e['chords'] == 'unknown'),
                                       candidates=int(e['cadence'] != 'unknown'))
            self.assertEqual(observed, expected, f'R{n:03} soft findings')
        self.assertEqual(totals, stats['soft'])
        with (HERE / 'audit' / 'rules.csv').open(encoding='utf-8', newline='') as source:
            published = {(r['profile'], r['rule'], int(r['weight'])): int(r['soft'])
                         for r in csv.DictReader(source)
                         if r['population'] == 'catalog' and r['severity'] == 'soft'}
        self.assertEqual(dict(counts), published)

    def test_soft_examples(self):
        if not DETAIL:
            self.skipTest('provide --detail for soft findings')
        examples = {
            (1, 'palestrina', audit.DISSONANCE, 2, 1, 0, '0'): ('D4', 'G4'),
            (2, 'chorale', audit.LEAP, 1, 1, 0, '16'): (None, 'E5'),
            (2, 'palestrina', audit.LEAP, 1, 1, 0, '16'): (None, 'E5'),
            (3, 'chorale', audit.PARALLEL, 3, 3, 2, '24'): ('E3', 'B3'),
            (17, 'chorale', audit.CROSSING, 1, 3, 2, '3'): ('B3', 'G#3'),
        }
        for n, events in audit.raw_groups(Path(DETAIL) / 'soft-events.jsonl'):
            if n > 17:
                break
            for e in events:
                key = (n, e['profile'], e['rule'], e['weight'], e['cf'], e['cp'], e['time'])
                if key not in examples:
                    continue
                low, high = examples.pop(key)
                if low is not None:
                    self.assertEqual(e['voices'][e['cf']]['pitch'], low)
                self.assertEqual(e['voices'][e['cp']]['pitch'], high)
                if n == 1:
                    self.assertEqual(e['chords'], [[7, 'major']])
                    self.assertIsNone(e['previousTime'])
                if n == 3:
                    self.assertEqual(e['chords'], [[4, 'minor']])
        self.assertFalse(examples)

    def test_review_queue_and_disagreement_controls(self):
        if not DETAIL:
            self.skipTest('provide --detail for the original hit streams')
        db = sqlite3.connect(':memory:')
        self.addCleanup(db.close)
        db.executescript(boundaries.SCHEMA)
        boundaries.frames(db, self.corpus)
        boundaries.index_hits(db, Path(DETAIL))
        with tempfile.TemporaryDirectory() as folder:
            sample = Path(folder) / 'sample.jsonl'
            labels = Path(folder) / 'negative-controls.jsonl'
            report = boundaries.summary(db, sample)
            self.assertEqual([s['boundaries'] for s in report['strata']], [8645, 19443, 0, 823])
            self.assertEqual([s['sampledSources'] for s in report['strata']], [25, 25, 0, 25])
            before = sample.read_bytes()
            rows = [audit.json.loads(s) for s in before.splitlines()]
            self.assertEqual(len({r['member'] for r in rows}), 75)
            self.assertTrue(all(set(r) == {'member', 'beat'} for r in rows))
            self.assertIsNone(report['falsePositiveRate'])
            self.assertIsNone(report['falseNegativeRate'])
            boundaries.summary(db, sample)
            self.assertEqual(sample.read_bytes(), before)
            case = dict(member=self.entries[277]['source']['member'], beat='46/2', reviewer='TEST-1',
                        phraseEnd=True, localKey='E', bassMotion='B2-E3', melodicGoal='E4',
                        cadence='authentic', reason='test-only disagreement control')
            for key in ('bassMotion', 'melodicGoal'):
                labels.write_text(audit.json.dumps({**case, key: ''}), encoding='utf-8')
                with self.assertRaisesRegex(ValueError, key):
                    boundaries.judgments(db, labels)
            member, beat = db.execute('''SELECT member, beat FROM frame WHERE candidate=1 AND member<>?
                                         ORDER BY member, beat LIMIT 1''', (case['member'],)).fetchone()
            controls = [case, dict(case, reviewer='TEST-2', bassMotion='B2-F3', melodicGoal='F4'),
                        dict(case, member=self.entries[7]['source']['member'], beat='11/2'),
                        dict(case, member=member, beat=beat, cadence='none', phraseEnd=False),
                        dict(case, beat='22', localKey='unknown')]
            labels.write_text('\n'.join(map(audit.json.dumps, controls)), encoding='utf-8')
            boundaries.judgments(db, labels)
            result = boundaries.summary(db, sample)
            self.assertEqual(result['disagreements'], [dict(member=case['member'], beat='23',
                             fields=['bassMotion', 'melodicGoal'])])
            self.assertEqual(result['counts']['indeterminate'], 1)
            self.assertEqual(result['falseNegativeRate'], 1)
            self.assertEqual(result['falsePositiveRate'], 1)
            with self.assertRaises(sqlite3.IntegrityError):
                boundaries.judgments(db, labels)

    def test_detail_controls(self):
        line = [{'pitch': {'letter': 'C', 'octave': 3, 'alter': 0}, 'duration': [1, 1]}]
        self.assertTrue(details.eligible(line))
        self.assertFalse(details.eligible(line + [dict(line[0], pitch=None)]))
        self.assertFalse(details.eligible(line + [dict(line[0], duration=[2, 1])]))
        self.assertEqual(details.sonorities([60, 64, 67, 60]), [(0, 'major')])
        self.assertEqual(details.sonorities([60, 67]), [])
        self.assertEqual(details.cadence([71, 62, 55], [72, 67, 64, 48])['tonic'], 0)
        self.assertEqual(details.cadence([71, 62, 55], [72, 67, 64, 52]), 'unknown')
        self.assertEqual(details.cadence([], [60]), 'unknown')
        with self.assertRaises(ValueError):
            details.lean_event(dict(line[0], duration=[1, 0]))

    def test_every_published_row(self):
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
            out = Path(tmp)
            audit.summarize(self.corpus, self.entries, self.raw, out)
            for name in ('by-number.csv', 'by-voice-pair.csv', 'rules.csv'):
                with self.subTest(name=name):
                    self.assertEqual((out / name).read_text(encoding='utf-8'),
                                     (HERE / 'audit' / name).read_text(encoding='utf-8'))

    def test_documented_findings(self):
        examples = [  # source time, part event and local XML <note> indices (cf, cp)
            ('R001', 1, 0, '0', '0', '0', (0, 0), (0, 0), None, audit.DISSONANCE),
            ('R003', 3, 2, '24', '6', '3', (30, 30), (4, 3), audit.PARALLEL, audit.PARALLEL),
            ('R017', 3, 2, '3', '2', '0', (3, 4), (0, 0), audit.CROSSING, None),
            ('R002', 1, 0, '16', '4a', '0', (15, 17), (0, 0), audit.LEAP, audit.LEAP),
            ('R150', 1, 0, '18', '5', '2', (17, 19), (2, 2), None, audit.DISSONANCE),
            ('R001', 3, 1, '55', '19', '0', (53, 54), (0, 0), None, audit.DISSONANCE),
        ]
        for n, cf, cp, t, measure, offset, events, notes, chorale, palestrina in examples:
            with self.subTest(number=n, pair=(cf, cp), time=t):
                result = audit.locate(self.corpus, self.entries, self.raw, (n, cf, cp, t))
                voices = next(s['voices'] for s in result['slices'] if s['time'] == t)
                pair = (voices[cf], voices[cp])
                for v in pair:
                    self.assertEqual((v['measure'], v['offsetAtTime']), (measure, offset))
                self.assertEqual(tuple(v['event'] for v in pair), events)
                self.assertEqual(tuple(v['noteIndex'] for v in pair), notes)
                for name, expected in zip(audit.PROFILES, (chorale, palestrina)):
                    self.assertEqual(result['matches'][name], [] if expected is None else [expected])

    def test_tie_boundary_and_subbeat_offsets(self):
        result = audit.locate(self.corpus, self.entries, self.raw, ('R017', 3, 2, '3'))
        before, at, _ = [s['voices'][3] for s in result['slices']]
        self.assertEqual((before['event'], at['event']), (3, 3))
        self.assertEqual((before['measure'], before['noteIndex'], before['ties']), ('1', 3, ['start']))
        self.assertEqual((at['measure'], at['noteIndex'], at['ties']), ('2', 0, ['stop']))
        result = audit.locate(self.corpus, self.entries, self.raw, ('R001', 1, 0, '15/2'))
        soprano = next(s['voices'][0] for s in result['slices'] if s['time'] == '15/2')
        self.assertEqual((soprano['segmentOffset'], soprano['offsetAtTime']), ('0', '1/2'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--corpus', default=CORPUS)
    parser.add_argument('--raw', default=RAW)
    parser.add_argument('--detail', default=DETAIL)
    opts, rest = parser.parse_known_args()
    CORPUS, RAW, DETAIL = opts.corpus, opts.raw, opts.detail
    unittest.main(argv=[sys.argv[0], *rest])
