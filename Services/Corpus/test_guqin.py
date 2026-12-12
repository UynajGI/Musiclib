"""用 GQ39 原表复核逐格读数、两版琴谱、合段和实演标注。"""
import argparse
from io import BytesIO
from pathlib import Path
import sys
import unittest
from xml.etree import ElementTree
from zipfile import ZipFile

import guqin


class GuqinTests(unittest.TestCase):
    archive = None

    @classmethod
    def setUpClass(cls):
        if cls.archive is None:
            raise unittest.SkipTest('provide --archive')
        cls.report = guqin.study(cls.archive)
        cls.scores, cls.clips = cls.report['scores'], cls.report['clips']
        cls.books, cls.readme = guqin.originals(cls.archive.read_bytes())

    def test_catalogue(self):
        self.assertIsNone(self.report['audio'])
        self.assertEqual((len(self.books), len(self.scores), len(self.clips)), (72, 32, 39))
        self.assertEqual(len(self.report['musicians']), 10)
        self.assertEqual(len(self.report['pieces']), 10)
        self.assertEqual(sum(len(p['sections']) for p in self.report['pieces'].values()), 31)
        for piece in self.report['pieces'].values():
            line = self.readme.splitlines()[piece['line'] - 1]
            for key in ('title', 'artist', 'cd', 'track'):
                self.assertIn(piece[key], line)
        self.assertIn('玉樓春曉', self.report['pieces']['yu']['title'])
        self.assertIn('張子謙', self.report['pieces']['yi']['artist'])
        self.assertEqual(self.report['totals'], dict(scoreRows=1929, writtenRows=2344, playedRows=2303,
                                                     sameLength=27, sameEFG=['yu01', 'yu04']))
        for name, clip in self.clips.items():
            meta = clip['metadata']['cells']
            self.assertEqual(meta['A'], name)
            self.assertEqual(int(meta['F']), len(clip['played']['notes']))

    def test_cells(self):
        sheets = list(self.scores.values()) + [c[k] for c in self.clips.values() for k in ('written', 'played')]
        for sheet in sheets:
            with ZipFile(BytesIO(self.books[sheet['file']])) as book:
                strings = []
                if 'xl/sharedStrings.xml' in book.namelist():
                    xml = ElementTree.fromstring(book.read('xl/sharedStrings.xml'))
                    strings = [''.join(s.itertext()) for s in xml.findall('{*}si')]
                source = ElementTree.fromstring(book.read(f"xl/worksheets/sheet{sheet['sheet']}.xml"))
            cells = {}
            for cell in source.iterfind('.//{*}c'):
                value = cell.findtext('{*}v')
                if value is not None:
                    cells[cell.attrib['r']] = strings[int(value)] if cell.get('t') == 's' else value
            indices = sorted(int(r[1:]) for r in cells if r[0] == 'E' and r[1:].isdigit() and r != 'E1')
            self.assertEqual([note['row'] for note in sheet['notes']], indices)
            for note in sheet['notes']:
                for col, value in note['cells'].items():
                    self.assertEqual(value, cells.get(f"{col}{note['row']}"))
        self.assertEqual({n for n, c in self.clips.items() if c['played']['columnK'] == 'contour'},
                         {'ciou02', 'jiou04'})
        header = self.clips['guan01']['played']['header']
        self.assertIn('noset', header['I'].lower())
        self.assertIn('duraion', header['K'].lower())
        self.assertTrue({'timbre', 'performancePitch'} <= {s['columnN'] for s in sheets if s['sheet'] == 1})

    def test_sources(self):
        for name, clip in self.clips.items():
            if name in ('yi07', 'yu06'):
                continue
            single = clip['sources']['singleEF']
            self.assertEqual(list(single.values()), [[]])
            source = self.scores[next(iter(single))]
            self.assertEqual(source['section'], clip['written']['section'])
        readings = self.clips['yi07']['sources']['singleEF']
        self.assertEqual({k: len(v) for k, v in readings.items()}, {'yi07_modulation': 0, 'yi07_originalmode': 65})
        clip = self.clips['yu06']
        self.assertEqual(clip['sources']['singleEF'], {})
        parts = clip['sources']['joined']['parts']
        self.assertEqual([(p['score'], len(p['scoreRows'])) for p in parts], [('yu03', 49), ('yu04', 5)])
        rows = clip['written']['notes']
        self.assertEqual([r for p in parts for r in p['clipRows']], [r['row'] for r in rows])
        sources = [note for p in parts for note in self.scores[p['score']]['notes']]
        for left, right in zip(sources, rows, strict=True):
            for col in 'EFGHIJKLM':
                self.assertEqual(left['cells'][col], right['cells'][col])

    def test_performances(self):
        identical = 0
        for clip in self.clips.values():
            left, right = clip['written']['notes'], clip['played']['notes']
            differences = clip['differencesEFG']
            if len(left) != len(right):
                self.assertIsNone(differences)
                continue
            changes = [(a['row'], b['row'], k) for a, b in zip(left, right, strict=True)
                       for k in 'EFG' if a['cells'][k] != b['cells'][k]]
            self.assertEqual(changes, [(d['left'], d['right'], k) for d in differences for k in d['columns']])
            if not changes:
                identical += len(right)
        self.assertEqual(identical, 56)

    def test_altered(self):
        with self.assertRaisesRegex(ValueError, 'archive digest'):
            guqin.originals(self.archive.read_bytes()[:-1])
        altered = {**self.scores['yu04'], 'notes': self.scores['yu04']['notes'][:-1]}
        with self.assertRaisesRegex(ValueError, 'yu06 coverage'):
            guqin.compare_sources('yu06', self.clips['yu06']['written'], {**self.scores, 'yu04': altered})


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--archive', type=Path, required=True)
    args, rest = cli.parse_known_args()
    GuqinTests.archive = args.archive
    unittest.main(argv=[sys.argv[0], *rest])
