"""从固定 Git 对象按行列核对曲谱卷界、题签和旧样本。"""
import argparse
import hashlib
from pathlib import Path
import sys
import unittest

import qupu_lines as q
from world import RANGES, qupu, source


class QupuTests(unittest.TestCase):
    root = None

    @classmethod
    def setUpClass(cls):
        if cls.root is None:
            raise unittest.SkipTest('provide --root')
        cls.lines = source(cls.root, 'qupu').decode().splitlines()
        cls.report = q.index(cls.lines)
        cls.rows = {r['line']: r for volume in cls.report['volumes'] for r in volume['rows']}

    def test_coordinates(self):
        self.assertEqual(list(self.rows), [i for i, s in enumerate(self.lines, 1) if i >= 244 and s.strip()])
        for volume in self.report['volumes']:
            active = None
            previous = None
            for row in volume['rows']:
                raw = self.lines[row['line']-1]
                self.assertEqual(hashlib.sha256(raw.encode()).hexdigest(), row['sha256'])
                self.assertEqual(raw[row['column']-1:row['end']], raw.strip())
                self.assertIsNone(row['checkedTitle'])
                self.assertIsNone(row['printedPage'])
                self.assertIsNone(row['pitches'])
                if row['heading']:
                    active = row['line']
                self.assertEqual(row['headingLine'], active)
                if row['inline']:
                    active = None
                if row['verse']:
                    self.assertEqual(row['previous']['line'], previous)
                previous = row['line']
                for mark in row['marks']:
                    self.assertEqual(raw[mark['column']-1:mark['end']], mark['literal'])
                for mark in row['privateUse']:
                    self.assertEqual(ord(raw[mark['column']-1]), int(mark['code'][2:], 16))
                    self.assertIsNone(mark['reading'])
                stop = 0
                for segment in row['segments']:
                    self.assertEqual(segment['column'], stop+1)
                    self.assertEqual(raw[segment['markColumn']-1:segment['markColumn']+1], '【'+segment['kind'])
                    stop = segment['end']

    def test_sample(self):
        original = qupu(self.lines)
        recovered = [(s['sectionLine'], s['sectionTitle'], n, s['title'], s['variant'])
                     for n, row in self.rows.items() if (s := row['sample'])]
        self.assertEqual(recovered, original)
        self.assertEqual(len(recovered), 130)
        self.assertEqual(sum(bool(r[-1]) for r in recovered), 6)
        self.assertEqual([r[0] for r in RANGES], [n for n, row in self.rows.items()
                                                if row['heading'] and row['heading']['kind'] == '引子'])
        self.assertEqual(self.rows[6516]['sample']['title'], '颗颗珠')
        self.assertEqual(self.rows[6518]['previous']['line'], 6516)
        self.assertIsNone(self.rows[6518]['sample'])
        self.assertEqual(self.rows[6522]['previous']['bare'], '烧夜香')
        self.assertIsNone(self.rows[6522]['headingLine'])
        self.assertEqual(self.rows[6522]['unresolvedAfter'], 6518)

    def test_headings(self):
        self.assertEqual(self.rows[1716]['heading']['mode'], '越调')
        self.assertIsNone(self.rows[6486]['heading']['mode'])
        self.assertEqual(self.rows[6486]['heading']['kind'], '引子')
        self.assertEqual(self.rows[3972]['inline']['label'], '南吕宫过曲')
        self.assertEqual(self.rows[6518]['inline']['label'], '过曲')
        self.assertIsNone(self.rows[3972]['heading'])
        self.assertIsNone(self.rows[3974]['headingLine'])
        self.assertEqual(self.rows[3974]['marks'][0]['literal'], '【一名梁州第七】')
        self.assertTrue(self.rows[3974]['marks'][0]['alias'])
        self.assertEqual(self.rows[3976]['previous']['bare'], '梁州序')
        self.assertEqual(self.report['totals']['incipitNotes'], [4468, 4474, 4478, 4630])
        for n in (4468, 4474, 4478):
            self.assertIsNone(self.rows[n]['heading'])
            self.assertIsNone(self.rows[n]['sample'])
        with self.assertRaisesRegex(ValueError, 'unpaired'):
            q.location(3974, self.lines[3973].removesuffix('】'))
        self.assertIsNone(q.heading(3972, 8, self.lines[3971]))


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--root', type=Path, required=True)
    args, rest = cli.parse_known_args()
    QupuTests.root = args.root
    unittest.main(argv=[sys.argv[0], *rest])
