"""从固定谱面回读落点、谱名、循环与声部入口。"""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

import rhythm_scores as rs


class RhythmTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        cls.report = rs.study(cls.sources)

    def test_interlock(self):
        report = self.report['kotekan']
        self.assertFalse(report['exclusive'])
        self.assertEqual(len(report['simultaneous']), 13)
        text = rs.read_source(self.sources, 'kotekan_intro.ly')
        lines = text.splitlines()
        for part in report['parts']:
            self.assertEqual(sum(e['length'] for e in part['events']), 32)
            for e in part['events']:
                token = (e['pitch'] or 'r') + str(16 // e['length'])
                self.assertIn(token, lines[e['line']-1].split())
        lines[202] = lines[202].replace('r16', 'r8')
        with self.assertRaisesRegex(ValueError, 'bars'):
            rs.kotekan('\n'.join(lines))
        lines[202] = '      \\include "other.ly"'
        with self.assertRaisesRegex(ValueError, 'token'):
            rs.kotekan('\n'.join(lines))

    def test_patterns(self):
        cuba = self.report['cuba']
        self.assertEqual([r['count'] for r in cuba['patterns'].values()], [5, 7, 5, 5, 7, 7, 10, 11, 7])
        self.assertEqual(cuba['patterns']['dostres']['label'], 'Clave Dos Tres')
        self.assertEqual(cuba['swapBars'], dict(son=[2, 4, 8, 11, 14], rumba=[2, 4, 8, 11, 15]))
        self.assertFalse(cuba['dostresEqualsSwappedSon'])
        text = rs.read_source(self.sources, 'patterns.js')
        with self.assertRaisesRegex(ValueError, 'hits'):
            rs.patterns(text.replace('[0,3,6,10,12]', '[0,3,6,6,12]'))
        with self.assertRaisesRegex(ValueError, 'sticking'):
            rs.patterns(text.replace('F . R L', '. . R L'))
        with self.assertRaisesRegex(ValueError, 'pattern line'):
            rs.patterns(text.replace('steps:16', 'steps:compute()'))

    def test_entry(self):
        scores = self.report['drums']
        self.assertEqual([[len(v['hits']) for v in s['voices']] for s in scores], [[9, 8, 12], [13, 11], [15, 14], [12]])
        comparisons = [pair for s in scores for pair in s['comparisons']]
        self.assertEqual([p['half'] for p in comparisons], [16, 16, 32, 24])
        self.assertEqual([len(p['actual']) for p in comparisons], [8, 12, 22, 14])
        for p in comparisons:
            self.assertFalse(p['strictEcho'])
            self.assertTrue(p['missing'] or p['extra'])
            self.assertIsNone(p['pitchedResponse'])
        self.assertEqual(scores[-1]['comparisons'], [])
        macrou = rs.read_source(self.sources, 'Macrou.html')
        self.assertIn('name="Signal"', macrou)
        with self.assertRaisesRegex(ValueError, 'attributes'):
            rs.drums('Macrou', macrou.replace('<!--', '').replace('-->', ''))
        sunu = rs.read_source(self.sources, 'Sunu.html')
        with self.assertRaisesRegex(ValueError, 'entry'):
            rs.drums('Sunu', sunu.replace('start="4m"', 'start="2m"'))

    def test_digest(self):
        with TemporaryDirectory() as directory:
            for name in rs.DIGESTS:
                (Path(directory) / name).write_bytes((self.sources / name).read_bytes() + b' ')
                with self.assertRaisesRegex(ValueError, 'digest'):
                    rs.read_source(Path(directory), name)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    RhythmTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
