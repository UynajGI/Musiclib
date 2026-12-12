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
        report = plucked.study(cls.inputs.features, cls.inputs.tones, None)
        cls.data = report['instruments']
        cls.originalKeys = set(report)
        if cls.inputs.octaves:
            cls.extra = plucked.experiment(cls.data, cls.inputs.octaves, cls.inputs.documentation)

    def experiment(self):
        if not self.inputs.octaves:
            self.skipTest('provide --octaves and --documentation')
        return self.extra

    def test_features(self):
        self.assertEqual(self.originalKeys, {'featuresSha256', 'tonesSha256', 'instruments'})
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

    def test_protocol(self):
        report = self.experiment()
        p = self.module
        protocol = report['protocol']
        self.assertFalse(protocol['instructions']['vibratoRequested'])
        self.assertEqual(protocol['transients']['timeConstantSeconds'], 0.125)
        manual = report['documentation']
        self.assertEqual({e['page'] for e in manual['excerpts']}, {2, 5, 8})
        self.assertTrue(manual['featureCalculationExcludesSpecialTones'])
        weighting = [e for e in manual['excerpts'] if 'fast' in e['term']]
        self.assertEqual([(e['page'], e['line']) for e in weighting], [(5, 34)])
        entry = weighting[0]
        line = entry['lines'][entry['line']-entry['firstLine']]
        self.assertIn('time-weightedfiltering(fast)', ''.join(line.casefold().split()))
        originals = [dict(line=i, file=row['FILE']) for i, row in p.feature_rows(self.inputs.features)
                     if row['Group'] == 'Plucked' and '_st_' in row['FILE']]
        self.assertEqual(len(originals), 12)
        self.assertEqual(report['conflictingFeatureRows'], originals)
        for data in self.data.values():
            for note in data['notes'].values():
                self.assertIsNone(note['technique'])
                self.assertIsNone(note['bandwidthHz'])

    def test_octave_exclusion(self):
        reports = self.experiment()['instrumentOctaves']
        from io import BytesIO
        from zipfile import ZipFile
        import h5py
        import numpy as np
        from directivity import angular_separation, prediction
        for name, report in reports.items():
            if name == self.module.GUITAR:
                missing, start, expected = 6, 80, [2.87534086, 1.74692740]
            else:
                missing, start, expected = 2, 31.5, [2.60847767, 2.39429324]
            with ZipFile(self.inputs.octaves) as archive, BytesIO(archive.read(report['member'])) as stream, \
                    h5py.File(stream, 'r') as source:
                centers = source['N'][:].ravel().tolist()
                pressure = np.asarray(source['Data.Real'][0], dtype=float)
                grid = source['ReceiverPosition'][:].reshape(32, 3)
            self.assertEqual(centers[:missing], report['missingHz'])
            self.assertEqual(centers[missing:], report['measuredHz'])
            self.assertEqual(report['cells'], 32 * (31 - missing))
            self.assertEqual((centers[missing], centers[-1]), (start, 20000))
            np.testing.assert_allclose(report['maeDb'], expected, atol=1e-7, rtol=0)
            np.testing.assert_array_equal(grid, self.data[name]['positions'])
            angles = angular_separation(grid)
            squared = pressure[:, missing:] ** 2
            errors = []
            for i, row in zip(range(32), report['directions'], strict=True):
                self.assertEqual(row['direction'], i)
                self.assertEqual(row['position'], grid[i].tolist())
                changed = squared.copy()
                changed[i] *= 100
                near, mean, estimate = prediction(changed, angles[i], i)
                self.assertNotIn(i, near)
                self.assertEqual(near.tolist(), row['neighbors'])
                np.testing.assert_allclose(mean, np.delete(squared, i, axis=0).mean(axis=0))
                weights = 1 / angles[i, near]
                np.testing.assert_allclose(estimate, (weights / weights.sum()) @ squared[near])
                error = 10 * np.log10(np.stack([mean, estimate]) / squared[i])
                np.testing.assert_allclose(error, row['errorDb'])
                errors.append(np.abs(error))
            np.testing.assert_allclose(np.mean(errors, axis=0), report['maeByHz'])
            np.testing.assert_allclose(np.mean(errors, axis=(0, 2)), report['maeDb'])

    def test_octave_mismatch(self):
        self.experiment()
        from zipfile import ZipFile
        p = self.module
        with self.assertRaisesRegex(ValueError, 'documentation digest'):
            p.documentation(self.inputs.features)
        with self.assertRaisesRegex(ValueError, 'octaves digest'):
            p.experiment(self.data, self.inputs.documentation, self.inputs.documentation)
        guitar = self.data[p.GUITAR]
        with ZipFile(self.inputs.octaves) as archive:
            with self.assertRaisesRegex(ValueError, 'positions'):
                p.octave_report(archive, p.GUITAR, dict(guitar, positions=guitar['positions'][::-1]))
            with self.assertRaisesRegex(ValueError, 'identity'):
                p.octave_report(archive, p.GUITAR, dict(guitar, notes=self.data[p.HARP]['notes']))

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
    cli.add_argument('--octaves', type=Path)
    cli.add_argument('--documentation', type=Path)
    PluckedTests.inputs, rest = cli.parse_known_args()
    if (PluckedTests.inputs.octaves is None) != (PluckedTests.inputs.documentation is None):
        cli.error('provide --octaves and --documentation together')
    unittest.main(argv=[sys.argv[0], *rest])
