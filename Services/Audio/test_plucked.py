"""以原始特征表和 SOFA 验证拨弦乐器的候选配对及方向预测。"""
import argparse
import hashlib
import json
from math import log10
from pathlib import Path
from statistics import fmean
import sys
from tempfile import TemporaryDirectory
import unittest


class PluckedTests(unittest.TestCase):
    inputs = None

    @classmethod
    def setUpClass(cls):
        if cls.inputs is None:
            raise unittest.SkipTest('provide --features and --tones')
        import plucked
        cls.module = plucked
        cls.data = plucked.study(cls.inputs.features, cls.inputs.tones, None)['instruments']

    def test_features(self):
        p = self.module
        originals = dict(p.feature_rows(self.inputs.features))
        for name, data in self.data.items():
            for dynamic, groups in data['features'].items():
                count = 0
                for tone, candidates in groups.items():
                    for record in candidates:
                        count += 1
                        fields = originals[record['line']]
                        self.assertEqual(record['fields'], fields)
                        self.assertEqual((fields['Group'], fields['Label'], fields['Dynamic'], fields['Pitch']),
                                         ('Plucked', name, dynamic, tone))
                self.assertEqual(count, 50 if name == p.GUITAR else 78)
        pair = self.data[p.GUITAR]['notes']['a2']
        self.assertIsNone(pair['uniqueResidualDb'])
        files = {r['file'] for r in pair['candidates']}
        self.assertEqual(len(files), 2)
        self.assertIn('Acoustic_guitar_modern_et_ff_a2', files)
        self.assertTrue(any('_st_ff_' in file for file in files))

    def test_power(self):
        p = self.module
        for name, data in self.data.items():
            residuals = []
            for tone, note in data['notes'].items():
                self.assertIsNone(note['technique'])
                self.assertEqual(note['bands'], 1+len(note['frequenciesHz']))
                self.assertGreater(note['unavailableHz'], note['frequenciesHz'][-1])
                power = 10 * log10(fmean(note['squaredPressurePa2']) * 54.63 / (2e-5)**2)
                feature = data['features']['ff'][tone]
                self.assertEqual([r['line'] for r in note['candidates']], [f['line'] for f in feature])
                for candidate in note['candidates']:
                    self.assertAlmostEqual(candidate['residualDb'], power - candidate['powerDb'])
                if len(feature) == 1:
                    residuals.append(power - feature[0]['powerDb'])
                else:
                    self.assertIsNone(note['uniqueResidualDb'])
            self.assertEqual(len(residuals), 38 if name == p.GUITAR else 78)
            self.assertAlmostEqual(data['summary']['biasDb'], fmean(residuals))

    def test_direction_exclusion(self):
        import numpy as np
        from directivity import angular_separation, prediction
        for data in self.data.values():
            distances = angular_separation(np.array(data['positions']))
            for note in data['notes'].values():
                energy = np.array(note['squaredPressurePa2'])
                for i, pair in enumerate(note['errorsDb']):
                    changed = energy.copy()
                    changed[i] *= 100
                    indices, constant, estimate = prediction(changed, distances[i], i)
                    self.assertNotIn(i, indices)
                    self.assertAlmostEqual(pair[0], 10 * log10(constant / energy[i]))
                    self.assertAlmostEqual(pair[1], 10 * log10(estimate / energy[i]))

    def test_unsubstantiated_technique(self):
        p = self.module
        blanks = p.evidence_template(self.data)
        self.assertEqual(len(blanks), 122)
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'input.json'
            original = self.inputs.features.resolve()
            with original.open('rb') as source:
                sha = hashlib.file_digest(source, 'sha256').hexdigest()
            row = dict(blanks[0], source=str(original), sourceSha256=sha, line=2, technique='Plucked')
            for field, value, reason in [('tone', 'absent', 'evidence tone'), ('tonesSha256', '0'*64, 'tonesSha256'),
                                         ('sourceSha256', '0'*64, 'digest'), ('line', 2, 'measurement identity')]:
                path.write_text(json.dumps([{**row, field: value}]), encoding='utf-8')
                with self.assertRaisesRegex(ValueError, reason):
                    p.attach(self.data, path)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--features', type=Path, required=True)
    cli.add_argument('--tones', type=Path, required=True)
    PluckedTests.inputs, rest = cli.parse_known_args()
    unittest.main(argv=[sys.argv[0], *rest])
