"""从两版原文与图像目录核对页标、双向映射、异文和字形候选。"""
import argparse
from collections import Counter
from pathlib import Path, PurePosixPath
import re
import sys
import unittest
from zipfile import ZipFile

import qupu_pages as q
from world import source


class PageTests(unittest.TestCase):
    inputs = None

    @classmethod
    def setUpClass(cls):
        if cls.inputs is None:
            raise unittest.SkipTest('provide --root, --text and --images')
        args = cls.inputs
        cls.report, cls.volumes = q.study(args.root, args.text, args.images)
        cls.old = source(args.root, 'qupu').decode().splitlines()
        with ZipFile(args.text) as z:
            cls.text = {PurePosixPath(name).name: z.read(name).decode() for name in z.namelist() if name.endswith('.txt')}
        with ZipFile(args.images) as z:
            cls.images = {PurePosixPath(name).name: z.read(name).decode().splitlines() for name in z.namelist()
                          if '/imglist/' in name and PurePosixPath(name).name in q.FILES}

    def test_index(self):
        inventory = self.report['inventory']
        self.assertEqual(len(self.report['contents']), 29)
        self.assertEqual((inventory['markers'], inventory['indexed'], len(inventory['gaps'])), (1028, 1027, 21))
        self.assertIsNone(inventory['missingPrintedPages'])
        self.assertFalse(inventory['imagesInspected'])
        for book in inventory['documents']:
            member, pages = book['member'], book['pages']
            original = self.text[member].splitlines()
            self.assertEqual([p['tag'] for p in pages], re.findall(r'<pb:([^>]+)>', self.text[member]))
            for page in pages:
                self.assertTrue(original[page['line']-1][page['column']-1:].startswith('<pb:'+page['tag']+'>'))
                if (image := page['image']) is None:
                    self.assertEqual(page['tag'], q.EXCEPTION)
                    continue
                fields = self.images[member][image['line']-1].split('\t')
                self.assertEqual(fields, [image['key'], image['label'], image['path']])
                self.assertEqual(q.BOOK+'_'+fields[1].replace(' ', '_'), page['tag'])
        left, odd, right = inventory['documents'][23]['pages'][2:5]
        self.assertTrue(left['image']['path'].endswith('0599a.png'))
        self.assertTrue(right['image']['path'].endswith('0599c.png'))
        self.assertIsNone(odd['image'])
        text = self.volumes[11]['wyg']['text']
        self.assertEqual(text[odd['start']-3:odd['start']+3], '憶秦娥長吁氣')
        self.assertIn('WYG1496-0599b', [g['identifier'] for g in inventory['gaps']])

    def test_bidirectional(self):
        total, complete, samples, verses = 0, 0, 0, 0
        for volume in self.volumes:
            raw = self.text[volume['body']]
            original = raw.splitlines()
            old, wyg = volume['legacy'], volume['wyg']
            self.assertEqual(wyg['text'], re.sub(r'<pb:[^>]+>|[¶\s]', '', raw[raw.index('<pb:'):]))
            self.assertEqual(wyg['text'], ''.join(original[n-1][c-1] for _, n, c in wyg['positions']))
            self.assertEqual(old['text'], ''.join(self.old[n-1][c-1] for n, c in old['positions']))
            index = self.report['inventory']['documents'][2*volume['volume']+1]
            for page in index['pages']:
                points = wyg['positions'][page['start']:page['stop']]
                self.assertTrue(all(tag == page['tag'] and line > page['line'] for tag, line, _ in points))
            matches = [(i, j) for i, j in enumerate(old['toWyg']) if j is not None]
            self.assertEqual(matches, [(i, j) for j, i in enumerate(wyg['toLegacy']) if i is not None])
            total += len(matches)
            for row in volume['lines']:
                a, b = row['start'], row['stop']
                self.assertEqual(old['text'][a:b], ''.join(self.old[row['line']-1].split()))
                mapped = [j for j in old['toWyg'][a:b] if j is not None]
                self.assertTrue(mapped)
                self.assertEqual(row['matchedPages'], list(dict.fromkeys(wyg['positions'][j][0] for j in mapped)))
                complete += len(mapped) == b-a
                samples += bool(row['sample']) and len(mapped) == b-a
                if row['verse']:
                    verses += 1
                    self.assertGreaterEqual(len(mapped)/(b-a), 0.75)
        self.assertEqual((total, complete, samples, verses), (148502, 2230, 123, 1176))

    def test_variants(self):
        for v in self.volumes:
            for side, mapping in [('legacy', 'toWyg'), ('wyg', 'toLegacy')]:
                data = v[side]
                altered = []
                for change in v['changes']:
                    piece = change[side]
                    a, b = piece['start'], piece['stop']
                    self.assertEqual(piece['text'], data['text'][a:b])
                    altered.extend(range(a, b))
                    if a < b:
                        self.assertEqual(piece['first'], data['positions'][a])
                        self.assertEqual(piece['last'], data['positions'][b-1])
                self.assertEqual(altered, [i for i, j in enumerate(data[mapping]) if j is None])
            marks = v['punctuation']
            right = {m['index']: m for m in marks['wyg']}
            for left in marks['legacy']:
                if (idx := left['counterpart']) is not None:
                    self.assertEqual(right[idx]['counterpart'], left['index'])
                    self.assertEqual(right[idx]['kind'].replace('韻', '韵'), left['kind'])
        self.assertEqual([v['volume'] for v in self.volumes if not v['punctuation']['sameSequence']], [5, 6, 8, 12, 13])
        v = self.volumes[12]
        self.assertEqual([p['start'] for p in v['unmatchedParentheses']], [628])
        self.assertIn('人在花下常斟春酒(韻)琵琶記)(坊本於巷字', v['wyg']['text'][600:650])

    def test_private_characters(self):
        possible = Counter()
        for v in self.volumes:
            old, wyg = v['legacy'], v['wyg']
            for row in v['lines']:
                for p in row['privateUse']:
                    self.assertIsNone(p['reading'])
                    if not (word := p['candidate']):
                        continue
                    j = word['start']
                    i = wyg['toLegacy'][j-1] + 1
                    self.assertEqual(wyg['toLegacy'][j+1], i+1)
                    self.assertTrue(row['start'] < i < row['stop']-1)
                    self.assertEqual(old['positions'][i], p['position'])
                    self.assertEqual(wyg['text'][j], word['text'])
                    possible[p['code'], word['text']] += 1
        self.assertEqual(possible.total(), 121)
        self.assertEqual(self.report['uniqueCandidateCodes'], 34)
        self.assertEqual(possible, Counter({(code, letter): n for code, options in self.report['candidates'].items()
                                            for letter, n in options.items()}))

    def test_different_lyrics(self):
        v = self.volumes[5]
        rows = {r['line']: r for r in v['lines']}
        title = rows[2318]
        self.assertEqual(self.old[2317].strip(), '皁罗袍')
        self.assertTrue(any(token['line'] == 64 and token['text'] == '皁羅袍' and token['tag'].endswith('010-2b')
                            for token in title['titleCandidates']))
        self.assertIn(q.BOOK+'_WYG_011-16b', title['matchedPages'])
        source_lines = self.text[v['body']].splitlines()
        self.assertIn('皁羅袍', source_lines[435])
        self.assertIn('陳大聲散曲', source_lines[440])
        self.assertTrue(self.old[2319].strip().startswith('翠被今宵寒重'))
        self.assertTrue(source_lines[437].strip().startswith('翠被今宵寒重'))
        self.assertIsNone(rows[2320]['pitches'])

    def test_wrong_sources(self):
        with self.assertRaisesRegex(ValueError, 'archive digest'):
            q.originals(self.inputs.images, q.TEXT, False)
        name = q.FILES[23]
        images = q.image_index('\n'.join(self.images[name]), 23)
        altered = self.text[name].replace(q.EXCEPTION, q.BOOK+'_WYG_023-2b')
        with self.assertRaisesRegex(ValueError, 'page order'):
            q.document(altered, images, 23)
        with self.assertRaisesRegex(ValueError, 'image order'):
            q.document(self.text[name], dict(reversed(list(images.items()))), 23)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ('--root', '--text', '--images'):
        cli.add_argument(option, type=Path, required=True)
    PageTests.inputs, rest = cli.parse_known_args()
    unittest.main(argv=[sys.argv[0], *rest])
