"""从 Saraga 归档逐句核对周期区间和原始标注位置。"""
import argparse
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import saraga


class SaragaTests(unittest.TestCase):
    archive = None

    @classmethod
    def setUpClass(cls):
        if cls.archive is None:
            raise unittest.SkipTest('provide --archive')
        cls.files = saraga.read_archive(cls.archive)
        cls.rows, cls.summary = saraga.study(cls.files)
        cls.example, = (r for r in cls.rows if r['mbid'] == 'bcb1c58d-e3f1-4fb7-a026-7d5a56c59107')

    def test_annotation_inventory(self):
        expected = {'carnatic': {'nonempty/nonempty': 98, 'nonempty/empty': 2, 'empty/nonempty': 15,
                                 'empty/empty': 2, 'missing/nonempty': 23, 'missing/empty': 1, 'missing/missing': 110},
                    'hindustani': {'nonempty/nonempty': 53, 'missing/nonempty': 22, 'missing/missing': 33}}
        for name, target in expected.items():
            counts = {}
            for path in self.files:
                if not path.endswith('.json') or f'/{name}/' not in path:
                    continue
                states = []
                for suffix in ('.mphrases-manual.txt', '.sama-manual.txt'):
                    raw = self.files.get(path.removesuffix('.json') + suffix)
                    if raw is None:
                        states.append('missing')
                    else:
                        states.append('nonempty' if raw.decode('utf-8-sig').strip() else 'empty')
                key = '/'.join(states)
                counts[key] = counts.get(key, 0) + 1
            self.assertEqual(counts, target)
            info = self.summary['traditions'][name]
            self.assertEqual(info['phraseSamaFiles'], counts)
            self.assertEqual(info['withBoth'], sum(n for k, n in counts.items() if 'missing' not in k))
            self.assertEqual(info['withBothNonempty'], counts['nonempty/nonempty'])

    def test_recording(self):
        row = self.example
        self.assertEqual(row['tradition'], 'hindustani')
        self.assertEqual([r['name'] for r in row['ragas']], ['Bhimapalās'])
        self.assertEqual([t['name'] for t in row['talas']], ['Jhaptāl', 'Tīntāl'])
        self.assertEqual(row['tonic']['hz'], '155.563492')
        first, second = [p for p in row['phrases'] if p['line'] in (11, 12)]
        self.assertEqual((first['onset'], first['duration'], first['notes'], first['crossed']),
                         ('286.696780045', '4.969070294', 'nSm', [3]))
        self.assertEqual((second['onset'], second['duration'], second['notes'], second['crossed']),
                         ('292.408888888', '2.948934240', 'mgRS', []))
        self.assertEqual((first['status'], second['status']), ('crossing', 'single'))
        self.assertEqual([m['seconds'] for m in row['sama'][1:4]], ['278.188', '286.752', '295.483'])
        self.assertEqual(second['startCycle']['left'], 3)
        self.assertEqual(second['endCycle']['right'], 4)
        self.assertIsNone(first['representative'])

    def test_full_intervals(self):
        for row in self.rows:
            paths = row['annotations']
            markers = {m['line']: Fraction(m['seconds']) for m in row['sama'] or []}
            if not row['phrases']:
                continue
            text = self.files[paths['phrases']].decode('utf-8-sig').splitlines()
            self.assertTrue(row['tonic'])
            for p in row['phrases']:
                columns = text[p['line']-1].split(maxsplit=3)
                self.assertEqual(columns[:3], [p['onset'], p['flag'], p['duration']])
                self.assertEqual(columns[3].strip() if len(columns) == 4 else None, p['notes'])
                self.assertIsNone(p['cents'])
                self.assertIsNone(p['transcriber'])
                start, end = Fraction(p['onset']), Fraction(p['end'])
                self.assertEqual(end-start, Fraction(p['duration']))
                self.assertEqual(p['crossed'], [i for i, t in markers.items() if start < t < end])
                for name, point in [('startCycle', start), ('endCycle', end)]:
                    cell = p[name]
                    if cell is None:
                        continue
                    a, b = markers[cell['left']], markers[cell['right']]
                    self.assertEqual(a + Fraction(cell['offset']), point)
                    self.assertEqual(a + Fraction(cell['phase'])*(b-a), point)
                    self.assertTrue(a <= point < b if name == 'startCycle' else a < point <= b)

    def test_half_open(self):
        path = self.example['annotations']['sama']
        marks, times = saraga.cycles(self.files[path], path)
        left, right = times[2:4]
        phrase = saraga.align(left, right, marks, times)
        self.assertEqual(phrase['status'], 'single')
        self.assertEqual(phrase['crossed'], [])
        self.assertEqual((phrase['startCycle']['phase'], phrase['endCycle']['phase']), ('0', '1'))
        later = saraga.align(left, right + Fraction(1, 10**9), marks, times)
        self.assertEqual(later['crossed'], [4])
        self.assertEqual(saraga.align(times[-1], times[-1]+1, marks, times)['status'], 'fromLast')
        self.assertEqual(saraga.align(times[-2], times[-1]+1, marks, times)['status'], 'pastLast')
        with self.assertRaisesRegex(ValueError, 'empty phrase'):
            saraga.align(left, left, marks, times)

    def test_tampering(self):
        row = self.example
        path = row['annotations']['sama']
        data = self.files[path].splitlines()
        data[2], data[3] = data[3], data[2]
        with self.assertRaisesRegex(ValueError, 'line 4 decreasing'):
            saraga.cycles(b'\n'.join(data), path)
        for key, reason in [(row['path'], 'metadata digest'), (path, 'annotation digest')]:
            with self.assertRaisesRegex(ValueError, reason):
                saraga.recordings({**self.files, key: self.files[key] + b' '})

    def test_replay(self):
        with TemporaryDirectory() as tmp:
            dest = Path(tmp) / 'derived'
            saraga.export(dest, self.rows, self.summary)
            with (dest / 'recordings.jsonl').open(encoding='utf-8') as stream:
                restored = list(map(json.loads, stream))
            self.assertEqual(len(restored), 359)
            self.assertEqual(restored, self.rows)
            self.assertEqual(saraga.summarize(restored), self.summary['traditions'])
            self.assertEqual(json.loads((dest / 'summary.json').read_text(encoding='utf-8')), self.summary)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    cli.add_argument('--archive', type=Path, required=True)
    args, rest = cli.parse_known_args()
    SaragaTests.archive = args.archive
    unittest.main(argv=[sys.argv[0], *rest])
