import math
import unittest

from masking import LISTENERS, OUTCOMES, ROWS, fit, study, thresholds


class MaskingTests(unittest.TestCase):
    def test_observer_errors(self):
        report = study(ROWS)
        self.assertEqual(report['silentGapMs'], 1)
        self.assertEqual([r['row'] for r in report['records']], [*range(1, 13), *range(1, 9)])
        for name, n, rmse in [('forward', 20, 3.4753417098178994), ('backward', 20, 3.6246379129507544),
                              ('combined', 40, 2.267928570303747)]:
            result = report['results'][name]
            self.assertEqual(result['observations'], n)
            self.assertAlmostEqual(result['rmseDb'], rmse)
            self.assertEqual([f['trainedOn'] for f in result['folds']], [[2], [1]])
            baseline = []
            for fold in result['folds']:
                self.assertEqual(len(fold['predictions']), n // 2)
                self.assertEqual(len(fold['coefficients']), 0 if name == 'combined' else 5)
                other = result['folds'][2 - fold['held']]['predictions']
                mean = sum(p['observedDbSL'] for p in other) / len(other)
                self.assertAlmostEqual(fold['constantDbSL'], mean)
                for p, training in zip(fold['predictions'], other, strict=True):
                    self.assertAlmostEqual(p['predictedDbSL'], training['observedDbSL'])
                    baseline.append((p['observedDbSL'] - mean) ** 2)
            self.assertAlmostEqual(result['constantRmseDb'], math.sqrt(sum(baseline) / n))
        first = report['results']['forward']['folds'][1]['coefficients'][0]
        self.assertEqual(first['shortDbSL'], 24.3)
        self.assertAlmostEqual(first['dbPerDecade'], 4.9)

    def test_additional_masking(self):
        records = study(ROWS)['records']
        self.assertEqual(records[0]['bandHz'], [0.5, 2000])
        self.assertEqual(records[-1]['bandHz'], [2000, 8000])
        for record in records:
            values = []
            for row in record['observations']:
                a, b = sorted([row['forward'], row['backward']])
                additional = row['combined'] - b - 10 * math.log1p(10 ** ((a - b) / 10)) / math.log(10)
                self.assertAlmostEqual(row['additionalDb'], additional)
                values.append(additional)
            self.assertAlmostEqual(record['meanAdditionalDb'], sum(values) / 2)
            self.assertEqual(record['rangeDb'] is not None, abs(values[0] - values[1]) > 2)
        self.assertLess(records[1]['observations'][0]['additionalDb'], 0)

    def test_split(self):
        series, _ = thresholds(ROWS)
        for held in LISTENERS:
            altered = []
            for row in ROWS:
                record = list(row)
                record[3 + held] = tuple(v + 10 for v in record[3 + held])
                altered.append(tuple(record))
            initial, changed = study(ROWS)['results'], study(altered)['results']
            for outcome in OUTCOMES:
                with self.assertRaisesRegex(ValueError, 'listener split'):
                    fit(series[outcome], held, outcome)
                old = initial[outcome]['folds'][held-1]
                new = changed[outcome]['folds'][held-1]
                self.assertEqual(old['constantDbSL'], new['constantDbSL'])
                self.assertEqual(old['coefficients'], new['coefficients'])
                for a, b in zip(old['predictions'], new['predictions'], strict=True):
                    self.assertEqual(a['predictedDbSL'], b['predictedDbSL'])
                    self.assertNotEqual(a['observedDbSL'], b['observedDbSL'])

    def test_rows(self):
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            study((*ROWS, ROWS[0]))
        with self.assertRaisesRegex(ValueError, 'conditions'):
            study([r for r in ROWS if r[1] != 'NoSπ'])
        for values, outcome in [((34.2, 33.5, 38.0), 'forward'), ((34.1, 33.4, 38.0), 'backward')]:
            with self.assertRaisesRegex(ValueError, 'inconsistent ' + outcome):
                study(((*ROWS[0][:4], values, ROWS[0][-1]), *ROWS[1:]))


if __name__ == '__main__':
    unittest.main()
