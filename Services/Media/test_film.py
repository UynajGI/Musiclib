"""回读实际解码与 Firefox 实播产物，核对逐帧计算及错误输入。"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest


class FilmTests(unittest.TestCase):
    inputs = None

    @classmethod
    def setUpClass(cls):
        if cls.inputs is None:
            raise unittest.SkipTest('provide --source and --run')
        import film
        cls.module = film
        cls.origin = film.extract(film.decode(cls.inputs.source))
        cls.raw = (cls.inputs.run / 'playback.json').read_bytes()
        cls.log = json.loads(cls.raw)
        cls.report = json.loads((cls.inputs.run / 'report.json').read_bytes())

    def test_readback(self):
        f = self.module
        self.assertEqual(self.origin, json.loads((self.inputs.run / 'source.json').read_bytes()))
        run = f.replay(self.origin, self.raw, self.report['logSha256'])
        self.assertEqual(dict(logSha256=f.sha(self.raw), **run), self.report)
        self.assertEqual(len(run['events']), 36)
        self.assertEqual([r['midi'] for r in run['events']], f.THEME * 4)
        self.assertEqual([r['centerCs'] for r in run['events'][::9]], [19, 504, 972, 1429])
        frames = self.log['frames']
        for event in run['events']:
            i, target = event['callback'], event['target']
            self.assertLess((target-1)*1001, event['centerCs']*240)
            self.assertGreaterEqual(target*1001, event['centerCs']*240)
            self.assertEqual(round(frames[i]['pts']*24000/1001), event['frame'])
            self.assertGreaterEqual(event['frame'], target)
            if i:
                self.assertLess(round(frames[i-1]['pts']*24000/1001), target)
            for index in event['pitchMatches']:
                self.assertIn(index, event['window'])
        self.assertGreater(run['summary']['pitchMatches'], 0)
        self.assertTrue(run['summary']['withinTwo'], run['summary']['deltas'])

    def test_changed_frames(self):
        f = self.module
        with self.assertRaisesRegex(ValueError, 'log digest'):
            f.replay(self.origin, self.raw + b' ', self.report['logSha256'])
        for key, value, reason in [('pts', self.log['frames'][0]['pts'], 'frame order'),
                                   ('active', not self.log['frames'][1]['active'], 'hysteresis'),
                                   ('level', -1, 'level'), ('hz', -1, 'spectrum')]:
            changed = deepcopy(self.log)
            changed['frames'][1][key] = value
            with self.assertRaisesRegex(ValueError, reason):
                f.playback(self.origin, changed)
        changed = deepcopy(self.log)
        changed['digest'] = '0'*64
        with self.assertRaisesRegex(ValueError, 'playback source'):
            f.playback(self.origin, changed)

    def test_transitions(self):
        frames = self.log['frames']
        changes = [i for i, r in enumerate(frames) if r['active'] != (i > 0 and frames[i-1]['active'])]
        self.assertEqual(changes, [r['callback'] for r in self.report['changes']])
        for index in changes:
            row = frames[index]
            self.assertTrue(row['level'] >= 70 if row['active'] else row['level'] <= 40)
        self.assertTrue(any(40 < r['level'] < 70 for r in frames))

    def test_annotation_fields(self):
        f = self.module
        blank = f.template(self.origin)
        self.assertEqual(blank, json.loads((self.inputs.run / 'template.json').read_bytes()))
        self.assertTrue(f.compare(blank, [])['pending'])
        with self.assertRaisesRegex(ValueError, 'provenance'):
            f.compare(blank, [blank])
        docs = [dict(deepcopy(blank), annotator=k, independent=True, source='test-only', locator='test')
                for k in ('test-a', 'test-b')]
        self.assertTrue(f.compare(blank, docs)['pending'])
        docs[0]['events'][0]['event'] = 'test'
        self.assertTrue(f.compare(blank, docs[:1])['pending'])
        docs[1]['events'][0]['rule'] = '1'
        docs[1]['events'][1]['event'] = 'test'
        self.assertTrue(f.compare(blank, docs)['pending'])
        docs[0]['events'][0]['rule'] = '0'
        self.assertFalse(f.compare(blank, docs)['pending'])
        docs[1]['events'][0]['event'] = 'test'
        pairs = f.compare(blank, docs)['comparisons']
        self.assertEqual([p['status'] for p in pairs[:3]], ['agree', 'undecided', 'disagree'])
        self.assertEqual(len(pairs), 108)
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            f.compare(blank, [docs[0], docs[0]])
        docs[1]['events'][0]['target'] += 1
        with self.assertRaisesRegex(ValueError, 'location'):
            f.compare(blank, docs)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--source', type=Path, required=True)
    cli.add_argument('--run', type=Path, required=True)
    FilmTests.inputs, rest = cli.parse_known_args()
    unittest.main(argv=[sys.argv[0], *rest])
