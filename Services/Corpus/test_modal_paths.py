"""回读五谱原行和 DiArMaqAr 各条引用。"""
import argparse
import json
import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import modal_paths as modal


class PathTests(unittest.TestCase):
    sources = None

    @classmethod
    def setUpClass(cls):
        if cls.sources is None:
            raise unittest.SkipTest('provide --sources')
        cls.tables = {name: json.loads((cls.sources / name).read_bytes()) for name in modal.TABLES}

    def test_readback(self):
        with TemporaryDirectory() as tmp:
            output = Path(tmp) / 'out'
            modal.study(self.sources, output)
            with (output / 'scores.jsonl').open(encoding='utf-8') as stream:
                scores = list(map(json.loads, stream))
            with (output / 'paths.jsonl').open(encoding='utf-8') as stream:
                entries = list(map(json.loads, stream))
        self.assertEqual([s['meter'] for s in scores], [[4, 4], [4, 4], [8, 8], [3, 4], [6, 4]])
        for score in scores:
            data = (self.sources / Path(score['path']).name).read_text(encoding='utf-8-sig').splitlines()
            t = Fraction(0)
            for event in score['events']:
                fields = data[event['line']-1].split('\t')
                self.assertEqual(fields[2:4], [event['Nota53'], event['NotaAE']])
                self.assertEqual(list(map(int, fields[4:9])), [event[k] for k in ('Koma53','KomaAE','Pay','Payda','Ms')])
                self.assertEqual(Fraction(event['start']), t)
                t += Fraction(int(fields[6]), int(fields[7]))
                self.assertEqual(Fraction(event['end']), t)
            self.assertEqual(str(t), score['total'])
        self.assertEqual(len(entries), 189)
        for entry in entries:
            table = 'maqamat.json' if entry['type'] == 'maqam' else 'ajnas.json'
            origin = self.tables[table][entry['position']-1]
            self.assertEqual(origin['idName'], entry['idName'])
            for ref in entry['references'] + entry['suyur']:
                self.assertEqual(self.tables['sources.json'][ref['sourceIndex']-1]['id'], ref['sourceId'])
            for route in entry['suyur']:
                source = origin['suyur'][route['position']-1]
                self.assertEqual((route['sourceId'], route['page']), (source['sourceId'], source['page']))
                for raw, item in zip(source['stops'], route['stops'], strict=True):
                    for k in ('type', 'value', 'startingNote', 'direction'):
                        self.assertEqual(raw.get(k), item[k])
                    if 'targetIndex' in item:
                        target = 'maqamat.json' if item['type'] == 'maqam' else 'ajnas.json'
                        self.assertEqual(self.tables[target][item['targetIndex']-1]['id'], raw['value'])

    def test_page_scope(self):
        records, summary = modal.arabic(self.sources)
        self.assertEqual(summary['catalogPages']['maqam'], {'single': 136, 'compound': 62})
        self.assertEqual(summary['catalogPages']['jins'], {'single': 46, 'compound': 4})
        rast, = (r for r in records if r['idName'] == 'maqam_rast')
        self.assertEqual([r['catalogReference'] for r in rast['suyur']], ['exact', 'absent', 'exact'])
        self.assertTrue(all(item['firstDifference'] for item in summary['comparisons']))
        changed = deepcopy(self.tables)
        del changed['maqamat.json'][0]['suyur'][0]['page']
        self.assertEqual(modal.paths(changed)[0]['suyur'][0]['pageStatus'], 'missing')

    def test_wrong_reference(self):
        for kind in ('maqam', 'jins'):
            tables = deepcopy(self.tables)
            item = next(s for r in tables['maqamat.json'] for p in r['suyur'] for s in p['stops'] if s['type'] == kind)
            item['value'] = '-1'
            with self.assertRaisesRegex(ValueError, f'{kind} -1'):
                modal.paths(tables)
        tables = deepcopy(self.tables)
        tables['maqamat.json'][0]['suyur'][0]['sourceId'] = 'absent'
        with self.assertRaisesRegex(ValueError, 'unknown source'):
            modal.paths(tables)

    def test_tampered_score(self):
        name = next(iter(modal.SCORES))
        file = self.sources / name
        with self.assertRaisesRegex(ValueError, 'SHA256'):
            modal.checked(file, modal.TABLES['sources.json'])
        for column, replacement, reason in [(0, '999', 'order'), (7, '0', 'duration'), (12, '0', 'Offset')]:
            lines = file.read_text(encoding='utf-8-sig').splitlines()
            parts = lines[2].split('\t')
            parts[column] = replacement
            lines[2] = '\t'.join(parts)
            with self.assertRaisesRegex(ValueError, reason):
                modal.parse_score(name, '\n'.join(lines).encode())


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    cli.add_argument('--sources', type=Path, required=True)
    args, rest = cli.parse_known_args()
    PathTests.sources = args.sources
    unittest.main(argv=[sys.argv[0], *rest])
