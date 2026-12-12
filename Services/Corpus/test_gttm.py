"""用 R278 的全曲原谱核对分析表、树的回读与篡改定位。"""
import argparse
import json
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import gttm
from import_chorales import write_json


class AnalysisTests(unittest.TestCase):
    inputs = None

    @classmethod
    def setUpClass(cls):
        if cls.inputs is None:
            raise unittest.SkipTest('provide --corpus and --wheel')
        cls.source, cls.result = gttm.original(*cls.inputs)
        cls.rows = cls.result['frames']
        cls.blank, cls.report = gttm.study(cls.source, cls.result, [])
        cls.ref = gttm.baseline(cls.result, cls.blank)

    def interpret(self, doc):
        return gttm.interpret(json.loads(json.dumps(doc)), self.blank, self.rows)

    def test_unsigned(self):
        self.assertEqual(self.report['status'], 'pending')
        self.assertEqual((self.report['imported'], self.report['comparisons']), ([], []))
        self.assertEqual(len(self.blank['frames']), 75)
        self.assertTrue(all(self.blank[k] is None for k in (*gttm.METADATA, 'independent', 'grouping')))
        self.assertTrue(all(r[k] is None for r in self.blank['frames'] for k in ('strength', *gttm.TREES)))
        self.assertEqual(self.report['events']['54'], [47, 57, 55, 58])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'unsigned.json'
            for doc in (self.blank, self.ref):
                write_json(path, doc)
                with self.assertRaisesRegex(ValueError, 'independent'):
                    gttm.study(self.source, self.result, [path])

    def test_reference_roundtrip(self):
        profile = self.interpret(self.ref)
        self.assertEqual(profile, self.report['reference'])
        self.assertEqual(profile['roots'], dict(timeSpan='0', prolongation='20'))
        self.assertEqual(profile['relationDifferences'], [])
        self.assertEqual(len(profile['preferenceConflicts']['importance']), 27)
        for kind in gttm.TREES:
            self.assertEqual(profile['preferenceConflicts'][kind], [])
            self.assertEqual(sum(len(r[kind]) for r in self.ref['frames']), 74)
            tree = self.result['hierarchy'][kind]
            for edge in tree['branches']:
                point = profile['points'][edge['child']]
                self.assertEqual(point[kind + 'Parent'], edge['parent'])
                if kind == 'prolongation':
                    self.assertEqual(point['connection'], edge['connection'])

    def test_source_controls(self):
        for t, i, field, wrong, event in [('22', 1, 'event', 25, 'A26'), ('22', 3, 'attack', True, 'B24'),
                                           ('54', 3, 'attack', False, 'B58'), ('55', 0, 'pitch', 'F4', 'S48')]:
            doc = deepcopy(self.ref)
            next(r for r in doc['frames'] if r['beat'] == t)['voices'][i][field] = wrong
            with self.assertRaisesRegex(ValueError, f'{t} {event} {field}'):
                self.interpret(doc)
        for key, value, error in [('beat', '1/8', 'frame order'), ('strength', True, 'strength'),
                                  ('timeSpan', ['0'], 'missing child'), ('prolongation', None, 'joins')]:
            doc = deepcopy(self.ref)
            doc['frames'][0][key] = value
            with self.assertRaisesRegex(ValueError, error):
                self.interpret(doc)
        doc = deepcopy(self.ref)
        doc['source']['sha256'] = 'changed'
        with self.assertRaisesRegex(ValueError, 'R278 source'):
            self.interpret(doc)

    def alternative(self):
        doc = deepcopy(self.ref)
        doc['grouping'] = '0'
        for i, frame in enumerate(doc['frames']):
            frame.update(strength=0 if i else 2, timeSpan=[frame['beat']] if i else [],
                         prolongation=[[frame['beat'], 'unknown']] if i else [])
        return doc

    def test_preferences_and_disagreements(self):
        alt = self.interpret(self.alternative())
        self.assertEqual(len(alt['preferenceConflicts']['timeSpan']), 74)
        self.assertEqual(alt['roots'], dict(timeSpan='55', prolongation='55'))
        report = gttm.compare(self.report['reference'], alt)
        self.assertEqual(report['firstDifference']['beat'], '0')
        for key in ('groupStart', 'groupsEnding', 'strength', 'timeSpanParent', 'prolongationParent',
                    'timeSpanHeads', 'prolongationHeads'):
            self.assertGreater(report['counts'][key]['differ'], 0)
        self.assertEqual(report['counts']['connection']['unresolved'], 75)
        for counts in report['counts'].values():
            self.assertEqual(sum(counts.values()), 75)
        doc = deepcopy(self.ref)
        label = next(pair for r in doc['frames'] for pair in r['prolongation'] if pair[1] == 'strong')
        label[1] = 'weak'
        changed = self.interpret(doc)
        self.assertEqual(len(changed['relationDifferences']), 1)
        diff = gttm.compare(self.report['reference'], changed)
        self.assertEqual(diff['counts']['connection']['differ'], 1)
        self.assertEqual(diff['firstDifference']['fields'], ['connection'])

    def test_structure_controls(self):
        second = self.rows[1]['beat']
        for grouping, error in [(['0', '0'], 'group start order'), (['0', second], 'block coverage'),
                                (['0', '-1'], 'unknown group start')]:
            doc = self.alternative()
            doc['grouping'] = grouping
            with self.assertRaisesRegex(ValueError, error):
                self.interpret(doc)
        doc = self.alternative()
        doc['frames'][1]['strength'] = 2
        with self.assertRaisesRegex(ValueError, 'pulse coverage'):
            self.interpret(doc)
        for kind in gttm.TREES:
            doc = self.alternative()
            doc['frames'][-1][kind] = []
            with self.assertRaisesRegex(ValueError, f'{kind} incomplete tree'):
                self.interpret(doc)
            doc['frames'][-1][kind] = ['0'] if kind == 'timeSpan' else [['0', 'strong']]
            with self.assertRaisesRegex(ValueError, f'{kind} 55 join 0 head'):
                self.interpret(doc)
        doc = self.alternative()
        doc['frames'][-1]['prolongation'][0][1] = 'invalid'
        with self.assertRaisesRegex(ValueError, 'connection'):
            self.interpret(doc)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    cli.add_argument('--corpus', type=Path, required=True)
    cli.add_argument('--wheel', type=Path, required=True)
    args, rest = cli.parse_known_args()
    AnalysisTests.inputs = args.corpus, args.wheel
    unittest.main(argv=[sys.argv[0], *rest])
