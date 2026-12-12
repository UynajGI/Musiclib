"""从两组原始试次和 MIDI 独立核对拟合、按曲误差和排重。"""
import argparse
import sys
import unittest
from fractions import Fraction
from math import sqrt
from pathlib import Path
from statistics import fmean, stdev

import cross_study as cross
import expectation


class CrossStudyTests(unittest.TestCase):
    repo = None

    @classmethod
    def setUpClass(cls):
        if cls.repo is None:
            raise unittest.SkipTest('provide --repo')
        cls.scores, cls.rows, cls.info = cross.load_studies(cls.repo)
        cls.report = cross.study(cls.scores, cls.rows, cls.info)

    def test_matching_and_scale(self):
        self.assertIsNone(self.report['listenerOverlap'])
        for name, listeners, missing in [('pearce', 40, 16), ('omigie', 24, 15)]:
            study = self.report['studies'][name]
            self.assertEqual((study['listeners'], study['missing'], study['notes']), (listeners, missing, 1038))
            self.assertIsNone(study['presentationOrder'])
            self.assertIsNone(study['missingReason'])
        shared = [(a, b) for a, left in self.scores['pearce'].items() for b, right in self.scores['omigie'].items()
                  if len(left) == len(right) and len({x-y for x, y in zip(left, right, strict=True)}) == 1]
        self.assertEqual(sorted(shared), [(name, name) for name in self.report['shared']])
        common = self.report['commonProbe']
        self.assertEqual((common['melody'], common['note']), ('hymn_127_b', 46))
        for name, oriented in [('pearce', 151), ('omigie', 58)]:
            ratings = [int(r['response']) for r in self.rows[name]
                       if expectation.probe(r) == ('hymn_127_b', 46) and not r['missing']]
            self.assertEqual(sum(8-y if name == 'pearce' else y for y in ratings), oriented)
            self.assertEqual(common[name]['mean'], oriented/len(ratings))

    def pairs(self, name):
        for r in self.rows[name]:
            if r['missing']:
                continue
            score = self.scores[name][r['melody']]
            x = abs(int(r['pitch']) - score[int(r['note'])-2])
            y = int(r['response'])
            yield r['melody'], x, 8-y if name == 'pearce' else y

    def test_fit_and_errors(self):
        for result in self.report['transfers']:
            train = list(self.pairs(result['train']))
            n = len(train)
            sx = sum(x for _, x, _ in train)
            sy = sum(y for _, _, y in train)
            sxx = sum(x*x for _, x, _ in train)
            sxy = sum(x*y for _, x, y in train)
            slope = Fraction(n*sxy - sx*sy, n*sxx - sx*sx)
            offset = (sy-slope*sx)/n
            self.assertAlmostEqual(result['model']['slope'], float(slope), places=12)
            self.assertAlmostEqual(result['model']['intercept'], float(offset), places=12)
            test = [r for r in self.pairs(result['target']) if r[0] not in self.report['shared']]
            for field in ('constant', 'linear'):
                mse = []
                for piece in result['byMelody']:
                    losses = [(y-(Fraction(sy, n) if field == 'constant' else offset+slope*x))**2
                              for m, x, y in test if m == piece['melody']]
                    self.assertEqual(len(losses), piece['n'])
                    mse.append(float(sum(losses)/len(losses)))
                    self.assertAlmostEqual(piece['mse'][field], mse[-1], places=12)
                half = stdev(mse)*1.96/sqrt(len(mse))
                self.assertAlmostEqual(result[field]['rmse'], sqrt(fmean(mse)), places=12)
                for i, sign in enumerate((-1, 1)):
                    self.assertAlmostEqual(result[field]['interval'][i], sqrt(fmean(mse)+sign*half), places=12)

    def test_tampering(self):
        p = self.rows['pearce']
        valid = next(r for r in p if not r['missing'])
        absent = next(r for r in p if r['missing'])
        for row, key, value, reason in [(valid, 'pitch', '-1', 'pitch'), (valid, 'onset', '-1', 'onset'),
                                        (valid, 'rt', '-1', 'response time'), (absent, 'rt', '0', 'missing fields')]:
            with self.assertRaisesRegex(ValueError, reason):
                cross.pearce_trials([dict(row, **{key: value})], self.scores['pearce'])
        path = self.repo / 'data' / expectation.PEARCE / 'stimuli/hymn_291_b.mid'
        for offset, reason in [(20, 'header'), (38, 'note 1')]:
            data = bytearray(path.read_bytes())
            data[offset] ^= 1
            with self.assertRaisesRegex(ValueError, reason):
                cross.pearce_track(path.stem, data)
        modified = dict(self.rows['omigie'][0], stimulusPitch='-1')
        with self.assertRaisesRegex(ValueError, 'probe at'):
            expectation.stimulus_responses([modified], self.scores['omigie'])

    def test_interval_leakage(self):
        for direction in self.report['transfers']:
            source, target = direction['train'], direction['target']
            test = {m['melody']: self.scores[target][m['melody']] for m in direction['byMelody']}
            cross.verify_split(self.scores[source], test)
            with self.assertRaisesRegex(ValueError, 'interval leakage'):
                cross.verify_split(self.scores[source], self.scores[target])
            test['transposed'] = [p+1 for p in self.scores[source]['hymn_127_b']]
            with self.assertRaisesRegex(ValueError, 'interval leakage transposed'):
                cross.verify_split(self.scores[source], test)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(add_help=False)
    cli.add_argument('--repo', type=Path, required=True)
    args, rest = cli.parse_known_args()
    CrossStudyTests.repo = args.repo
    unittest.main(argv=[sys.argv[0], *rest])
