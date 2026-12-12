"""回读两份 Kuku 原谱及八首 mandingue 的双声部鼓点。"""
import argparse
from pathlib import Path
import sys
import unittest

import cercle


class CercleTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        cls.report = cercle.study(cls.sources)
        cls.lua = (cls.sources / 'rhythms.lua').read_text(encoding='utf-8')
        cls.html = (cls.sources / 'Kuku.html').read_text(encoding='utf-8')

    def test_sources(self):
        lines = self.lua.splitlines()
        for score in self.report['scores']:
            self.assertIn(score['origin'], lines[score['line']])
            self.assertIn(score['src'], lines[score['line']+1])
            for role, part in score['parts'].items():
                line = lines[part['line']-1].strip()
                self.assertTrue(line.startswith(role+' = '))
                code = line.split('"')[1].replace(' ', '')
                self.assertEqual(code, part['symbols'])
                self.assertEqual(part['flam'], [i for i, char in enumerate(code) if char == 'f'])
            for pair in score['comparisons']:
                call = score['parts']['call']['symbols']
                reply = score['parts'][pair['drum']]['symbols']*pair['cycles']
                self.assertEqual(len(call), len(reply))
                diff = [i+len(call) for i, (a, b) in enumerate(zip(call, reply, strict=True)) if (a == '.') != (b == '.')]
                self.assertEqual(pair['differences'], diff)
                self.assertFalse(pair['strictEcho'])
        last = self.report['scores'][-1]
        self.assertEqual(last['parts']['call']['line'], 130)
        self.assertEqual([p['cycles'] for p in last['comparisons']], [2, 2])

    def test_kuku(self):
        kuku = self.report['scores'][0]
        self.assertIn('Manian (Konianke), forest Guinea and Ivory Coast', kuku['origin'])
        self.assertEqual(kuku['parts']['call']['flam'], [0])
        for pair in self.report['kuku']:
            code = self.html.splitlines()[pair['htmlLine']-1].split('rhythm="')[1].split('"')[0]
            left = kuku['parts'][pair['role']]['symbols']
            self.assertEqual(pair['hitsDifferent'], [i for i in range(16) if (left[i] == '.') != (code[i] == '-')])
        self.assertEqual([(r['luaLine'], r['htmlLine']) for r in self.report['kuku']], [(28, 37), (30, 39), (31, 40)])
        self.assertEqual(self.report['kuku'][0]['symbolsDifferent'], [0, 10, 11, 12])

    def test_controls(self):
        lines = self.lua.splitlines()
        for line, update, reason in [(28, '    call = compute(),', 'parts'),
                                     (130, lines[130], 'parts'),
                                     (130, lines[130].replace('brk_call', 'call'), 'length'),
                                     (27, lines[26].replace('S1', 'S9'), 'reference')]:
            changed = list(lines)
            changed[line-1] = update
            with self.assertRaisesRegex(ValueError, reason):
                cercle.pieces('\n'.join(changed))
        changed = self.html.replace('T-tT-t-Tt-SsS---', 'T-tT-t-Tt-S-S---')
        self.assertEqual(cercle.cross(self.report['scores'][0], changed)[0]['hitsDifferent'], [])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    CercleTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
