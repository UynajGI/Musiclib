"""用固定原谱、边界数据库和 When in Rome 核对终止筛查与盲审文件。"""
import argparse
import json
import sys
import unittest
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import cadences
from audit_report import load


class CadenceTests(unittest.TestCase):
    inputs = None

    @classmethod
    def setUpClass(cls):
        if cls.inputs is None:
            raise unittest.SkipTest('provide --wheel, --rome and --database')
        cls.sources, cls.records, cls.missing = cadences.scan(*cls.inputs)
        cls.sample = cadences.sheet(cls.records, cadences.scope(cls.records, 'sample', None))

    def test_coverage(self):
        rows = list(self.records.values())
        self.assertEqual(sum(r['legacy'] and bool(r['phrase']['marks']) for r in rows), 541)
        self.assertEqual(sum(len(s['numbers']) for s in self.sources.values()), 371)
        self.assertEqual(len(cadences.scope(self.records, 'all', None)), 28911)
        self.assertTrue(any(r['keys']['ambiguous'] for r in rows))
        self.assertTrue(any(r['spelled'] and not r['legacy'] for r in rows))
        self.assertTrue(any(r['legacy'] and not r['spelled'] for r in rows))
        self.assertEqual({v['number'] for v in self.missing if v['status'] == 'fileConflict'}, {46, 248})
        for row in rows:
            self.assertEqual(row['spelled'], all(row['tests'].values()))
            if row['spelled']:
                self.assertTrue(row['keys']['supported'])
                self.assertTrue(row['phrase']['marks'] or any(row['phrase'].values()))
        member, = (m for m, data in self.sources.items() if 278 in data['numbers'])
        closing = self.records[member, '55']
        self.assertEqual(closing['events'], [48, 58, 57, 59])
        self.assertTrue(closing['phrase']['fermata'])
        self.assertEqual(closing['keys']['documented'], ['E'])
        self.assertEqual(closing['keys']['supported'], ['E'])
        self.assertEqual(closing['bassMotion'], [3, 5])
        self.assertEqual(closing['sopranoMotion'], [-1, -2])

    def test_blind_roundtrip(self):
        with TemporaryDirectory() as tmp:
            dest = Path(tmp) / 'out'
            cadences.export(dest, self.sources, self.records, self.missing, self.sample, {})
            stats = load(dest / 'summary.json')
            self.assertEqual(stats['states']['unreviewed'], len(self.sample))
            self.assertEqual(stats['outsideScope'] + len(self.sample), 28911)
            counts = Counter(cadences.stratum(r) for r in self.records.values())
            for cell in stats['strata']:
                n = counts[cadences.stratum(cell)]
                self.assertEqual((cell['boundaries'], cell['assigned']), (n, min(n, 25)))
            for method in cadences.SCREENS:
                self.assertIsNone(stats['decided'][method]['falsePositiveRate'])
                self.assertIsNone(stats['decided'][method]['falseNegativeRate'])
            blind = dest / 'blind.jsonl'
            self.assertEqual(cadences.scope(self.records, 'sample', blind), list(self.sample))
            self.assertFalse(cadences.reviews(self.sample, [blind]))
            for row in map(json.loads, blind.read_text(encoding='utf-8').splitlines()):
                self.assertEqual(set(row) - set(cadences.ANSWERS),
                                 {'ticket', 'member', 'beat', 'events', 'measure', 'offset'})
                self.assertTrue(all(row[k] is None for k in cadences.ANSWERS))

    def test_scope_disagreements_and_denominators(self):
        tasks = list(self.sample.values())
        cases = [next(t for t in tasks if cadences.stratum(self.records[t['member'], t['beat']]) == pair)
                 for pair in [(False, False), (False, True), (True, False), (True, True)]]
        extra = [t for t in tasks if t not in cases]
        def control(task, positive):
            return dict(**task, reviewer='TEST-1', phraseEnd=positive, localKey='TEST', bassMotion='TEST',
                        melodicGoal='TEST', cadence='authentic' if positive else 'none', reason='test-only control')
        first = [control(t, i in (1, 3)) for i, t in enumerate(cases)]
        first += [control(extra[0], True), dict(control(extra[1], False), localKey='unknown')]
        second = [dict(first[3], reviewer='TEST-2'), dict(first[4], reviewer='TEST-2', bassMotion='changed')]
        with TemporaryDirectory() as tmp:
            a, b = Path(tmp) / 'a.jsonl', Path(tmp) / 'b.jsonl'
            a.write_text('\n'.join(map(json.dumps, first)), encoding='utf-8')
            b.write_text('\n'.join(map(json.dumps, second)), encoding='utf-8')
            grouped = cadences.reviews(self.sample, [a, b])
            report = cadences.evaluate(self.records, self.sample, grouped)
            self.assertEqual(report['states'], dict(unreviewed=len(tasks)-6, disputed=1, indeterminate=1, decided=4))
            self.assertEqual([r['differingFields'] for r in report['details'] if r['status'] == 'disputed'],
                             [['bassMotion']])
            for method, rate in [('legacy', 0.5), ('spelled', 0)]:
                results = report['decided'][method]
                self.assertEqual((results['reviewedPositive'], results['reviewedNegative']), (2, 2))
                self.assertEqual((results['falsePositiveRate'], results['falseNegativeRate']), (rate, rate))
                self.assertEqual(report['multipleAgreed'][method]['tp'], 1)
            with self.assertRaisesRegex(ValueError, 'duplicate reviewer'):
                cadences.reviews(self.sample, [a, a])
            with self.assertRaisesRegex(ValueError, 'outside scope'):
                cadences.reviews({}, [a])
            for key, value in [('ticket', 'changed'), ('events', []), ('measure', 'changed')]:
                b.write_text(json.dumps(dict(first[0], **{key: value})), encoding='utf-8')
                with self.assertRaisesRegex(ValueError, 'changed task'):
                    cadences.reviews(self.sample, [b])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    for key in ('wheel', 'rome', 'database'):
        cli.add_argument('--' + key, type=Path, required=True)
    args, remaining = cli.parse_known_args()
    CadenceTests.inputs = args.wheel, args.rome, args.database
    unittest.main(argv=[sys.argv[0], *remaining])
