"""从两种韩国谱本的固定 ZIP 检查全谱原行、时值及错序。"""
import argparse
import json
import sys
import unittest
import xml.etree.ElementTree as ET
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import jeongganbo as jg


class JeongganboTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        temp = TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.output = Path(temp.name) / 'out'
        cls.summary = jg.study(cls.sources, cls.output)
        with (cls.output / 'scores.jsonl').open(encoding='utf-8') as stream:
            cls.example = next(s for s in map(json.loads, stream) if s['title'] == '관악영산회상 가락덜이')
        with ZipFile(cls.sources / 'jg_text.zip') as jg_zip, ZipFile(cls.sources / 'musicxml.zip') as xml_zip:
            cls.text = jg_zip.read(cls.example['text'])
            cls.xml = xml_zip.read(cls.example['xml'])

    def test_readback(self):
        path = self.output / 'scores.jsonl'
        with path.open(encoding='utf-8') as stream, ZipFile(self.sources / 'jg_text.zip') as texts, \
                ZipFile(self.sources / 'musicxml.zip') as scores:
            for score in map(json.loads, stream):
                text, xml = texts.read(score['text']), scores.read(score['xml'])
                jg.verify_pair(score, text, xml)
                original = text.decode('utf-8-sig').splitlines()
                for part in score['parts']:
                    for row in part['rows']:
                        self.assertEqual('|'.join(row['cells']).strip(), original[row['line']-1].strip())
                    if len(part['rows']) != len(part['measures']):
                        self.assertIsNone(part['alignment'])
                        continue
                    for row, bar, link in zip(part['rows'], part['measures'], part['alignment']['pairs'], strict=True):
                        self.assertEqual(link['line'], row['line'])
                        self.assertEqual(link['measure'], bar['index'])
                        self.assertEqual(Fraction(link['quartersPerCell'])*len(row['cells']), Fraction(bar['quarters']))

    def test_original_examples(self):
        parts = self.example['parts']
        self.assertEqual([p['instrument'] for p in parts], ['daegeum', 'piri', 'haegeum', 'ajaeng'])
        for part in parts:
            self.assertEqual((len(part['rows']), len(part['measures'])), (10, 10))
        first = parts[0]
        self.assertEqual(first['rows'][0]['positions'][0], [':0'])
        self.assertEqual(len(first['rows'][0]['cells']), 10)
        note = first['measures'][0]['notes'][0]
        self.assertTrue(note['grace'])
        self.assertEqual(note['pitch'], dict(step='B', alter='-1', octave='5'))
        self.assertEqual(note['duration'], '0')
        mismatch = {r['name'].split('_')[0]: (r['rows'], r['measures'])
                    for r in self.summary['unaligned'] if r['index'] == 1}
        for title, counts in [('수제천', (23, 22)), ('여민락', (224, 160)), ('관악영산회상 상령산', (14, 19))]:
            self.assertEqual(mismatch[title], counts)

    def test_order_and_missing_line(self):
        changed = deepcopy(self.example)
        changed['parts'].reverse()
        with self.assertRaisesRegex(ValueError, 'instrument order'):
            jg.verify_pair(changed, self.text, self.xml)
        changed = deepcopy(self.example)
        changed['parts'][0]['rows'].pop(2)
        with self.assertRaisesRegex(ValueError, 'source lines'):
            jg.verify_pair(changed, self.text, self.xml)
        changed = deepcopy(self.example)
        changed['parts'][0]['measures'][0]['notes'][0]['grace'] = False
        with self.assertRaisesRegex(ValueError, 'XML measures'):
            jg.verify_pair(changed, self.text, self.xml)
        xml = ET.fromstring(self.xml)
        xml.append(xml.find('part'))
        with self.assertRaisesRegex(ValueError, 'part order'):
            jg.pair(self.example['name'], self.text, ET.tostring(xml))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    JeongganboTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
