"""原页、人工字表与导出谱的逐项核查。"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
import unittest
from xml.etree import ElementTree as ET

import east_asia as ea


class EastAsiaTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        cls.report = ea.study(cls.sources)
        cls.gold = json.loads(ea.read(cls.sources, '107_gold.json'))
        cls.alignment = json.loads(ea.read(cls.sources, '107_alignment.json'))
        cls.xml = ET.fromstring(ea.read(cls.sources, '107.musicxml'))
        cls.size = ea.dimensions(ea.read(cls.sources, '107.jpg'))

    def test_boxes(self):
        page = self.report['kunqu']
        self.assertEqual(page['characters'][15]['char'], '而')
        self.assertEqual(page['characters'][15]['events'], [])
        self.assertEqual((page['lyricCount'], page['extensions'], page['pitched'], len(page['rests'])), (40, 49, 89, 3))
        self.assertNotEqual(page['characters'][0]['goldIndex'], 1)
        for char in page['characters']:
            raw = self.gold['lyrics'][char['goldIndex']-1]
            self.assertEqual([*char['bbox']], raw['bbox'])
            self.assertEqual(char['char'], raw['char'])
            for event in char['events']:
                m = self.xml.find(f"part/measure[@number='{event['measure']}']")
                note = m.findall('note')[event['position']-1]
                self.assertEqual(event['label'], 'note-' + note.findtext('pitch/step') + note.findtext('pitch/octave'))
        reversed_gold = dict(self.gold, lyrics=self.gold['lyrics'][::-1])
        reordered = ea.kunqu(reversed_gold, self.alignment, self.xml, self.size)
        self.assertEqual([r['events'] for r in page['characters']], [r['events'] for r in reordered['characters']])

    def test_tampering(self):
        for field, value, reason in [('lyric_label', '错', 'character'),
                                     ('lyric_bbox', self.alignment[1]['lyric_bbox'], 'character')]:
            rows = deepcopy(self.alignment)
            rows[0][field] = value
            with self.assertRaisesRegex(ValueError, reason):
                ea.kunqu(self.gold, rows, self.xml, self.size)
        changed = deepcopy(self.gold)
        changed['lyrics'][1]['bbox'] = changed['lyrics'][0]['bbox']
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            ea.kunqu(changed, self.alignment, self.xml, self.size)
        xml = deepcopy(self.xml)
        xml.find('.//pitch/step').text = 'A'
        with self.assertRaisesRegex(ValueError, 'pitch 1'):
            ea.kunqu(self.gold, self.alignment, xml, self.size)
        xml = deepcopy(self.xml)
        xml.find('.//lyric/extend').set('type', 'start')
        with self.assertRaisesRegex(ValueError, 'extension'):
            ea.kunqu(self.gold, self.alignment, xml, self.size)

    def test_pages(self):
        for score in self.report['papers']:
            name = score['name']
            pages = subprocess.check_output(['pdftotext', '-layout', str(self.sources / f'{name}.pdf'), '-'],
                                            encoding='utf-8').split('\f')
            self.assertTrue(score['datesDiffer'])
            self.assertEqual(len(score['pairs']), 19)
            for pair in score['pairs']:
                for page, tag in enumerate(('first', 'second')):
                    marker = pair[tag]
                    symbol = pages[page].splitlines()[marker['line']-1][marker['column']-1]
                    self.assertEqual(symbol, chr(ord('①') + pair['number']-1))
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                ea.score_page(name, 1, pages[0].replace('②', '①'))
            with self.assertRaisesRegex(ValueError, 'dates'):
                ea.score_page(name, 1, pages[0].replace('2', '3'))
        self.assertEqual(self.report['papers'][0]['pages'][1]['style'], '都山譜')

    def test_kinko(self):
        for score in self.report['digital']:
            original = json.loads((self.sources / score['file']).read_bytes())
            self.assertEqual(score['composer'], original['composer'])
            self.assertEqual(score['style'], 'kinko')
            for i, (event, note) in enumerate(zip(score['events'], original['notes'], strict=True), 1):
                self.assertEqual(event, dict(index=i, **note))
        self.assertEqual([e['accidental'] for s in self.report['digital'] for e in s['events'] if 'accidental' in e],
                         ['chu-meri'])


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    EastAsiaTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
