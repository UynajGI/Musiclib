"""逐行回读 Shour 分句与 DaMuSc 乐器测量。"""
import argparse
import csv
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import shour_damusc as sd


class TuningTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        cls.pieces = sd.shour(cls.sources)['pieces']
        cls.scales = sd.damusc(cls.sources)['scales']

    def test_boundaries(self):
        unmatched, nested = [], []
        for piece in self.pieces:
            index = piece['index']
            with (self.sources / f'shour{index:02}.csv').open(encoding='utf-8-sig', newline='') as stream:
                reader = csv.DictReader(stream)
                original = {reader.line_num: r[sd.PITCH].strip() for r in reader}
            marks = {k: v for k, v in original.items() if v in ('[', ']')}
            self.assertEqual(marks, {r['line']: r['symbol'] for r in piece['markers']})
            for first, last in piece['pairs']:
                self.assertEqual((marks.pop(first), marks.pop(last)), ('[', ']'))
                self.assertLess(first, last)
                for a, b in piece['pairs']:
                    self.assertFalse(first < a < last < b)
                    if first < a < b < last:
                        nested.append((index, first, a))
            self.assertEqual(marks, {m['line']: m['symbol'] for m in piece['unpaired']})
            unmatched.extend((index, i, v) for i, v in marks.items())
        self.assertTrue(nested)
        self.assertEqual(unmatched, [(6, 145, ']'), (10, 2, '[')])
        self.assertEqual(sum(len(p['pairs']) for p in self.pieces), 76)

    def test_intervals(self):
        self.assertEqual(self.pieces[6]['columns'][0], ' ')
        self.assertLess(self.pieces[9]['columns'].index('Intervals'), self.pieces[9]['columns'].index(sd.MIDI))
        for piece in self.pieces:
            with (self.sources / f"shour{piece['index']:02}.csv").open(encoding='utf-8-sig', newline='') as stream:
                table = csv.DictReader(stream)
                rows = {table.line_num: r for r in table}
            for diff in piece['differences']:
                left, right = rows[diff['previous']], rows[diff['line']]
                self.assertEqual(int(right['Intervals']), diff['reported'])
                delta = 2 * (int(right[sd.MIDI]) - int(left[sd.MIDI]))
                delta += int(right[sd.PITCH] in ('Ak', 'Dk')) - int(left[sd.PITCH] in ('Ak', 'Dk'))
                self.assertEqual(diff['computed'], delta)
                self.assertNotEqual(delta, diff['reported'])
        raw = (self.sources / 'shour05.csv').read_bytes()
        changed = raw.splitlines(keepends=True)
        changed[121] = changed[121].replace(b',58,', b',59,')
        altered = sd.shour_piece(5, b''.join(changed))
        self.assertEqual(next(d['computed'] for d in altered['differences'] if d['line'] == 122), -2)

    def test_source_digest(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for name, raw in sd.shour_inputs(self.sources).items():
                (root / name).write_bytes(raw + (b' ' if name == 'shour08.csv' else b''))
            with self.assertRaisesRegex(ValueError, 'digest'):
                sd.shour_inputs(root)
            (root / 'measured_scales.csv').write_bytes((self.sources / 'measured_scales.csv').read_bytes() + b' ')
            with self.assertRaisesRegex(ValueError, 'digest'):
                sd.damusc_inputs(root)

    def test_tunings(self):
        source = sd.damusc_inputs(self.sources)
        refs = {r['RefID']: r for r in source['sources.csv']}
        scales = {r['MeasuredID']: r for r in source['measured_scales.csv'] if r['Culture'] == 'Gamelan'}
        self.assertEqual(set(scales), {r['MeasuredID'] for r in self.scales})
        for record in self.scales:
            raw = scales[record['MeasuredID']]
            self.assertEqual(record['source']['line'], refs[raw['RefID']]['line'])
            self.assertEqual(record['Tonic'], raw['Tonic'])
            gaps = list(map(int, raw['Intervals'].split(';')))
            self.assertEqual(record['total'], sum(gaps))
            self.assertEqual(record['cumulative'], [sum(gaps[:n]) for n in range(len(gaps)+1)])
        self.assertTrue(any(r['total'] != 1200 for r in self.scales))
        by_id = {r['MeasuredID']: r for r in self.scales}
        self.assertEqual(by_id['M0404']['cumulative'], [0, 228, 484, 728, 960, 1200])
        self.assertEqual(by_id['M0408']['cumulative'], [0, 137, 446, 575, 687, 820, 1098, 1200])
        self.assertEqual(by_id['M0408']['Instrument'], 'Gamband and Bonang and Saron')
        with self.assertRaisesRegex(ValueError, 'RefID'):
            sd.gamelan({**scales['M0404'], 'RefID': 'missing'}, refs)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    TuningTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
