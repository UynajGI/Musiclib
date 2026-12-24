import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

import numpy as np

from Services.Benchmark.v3.irt import fit
from Services.Benchmark.v3.penalty_recovery import main, paired_fit, recovery
from Services.Benchmark.v3.simulate import generate, trial


class PenaltyRecoveryTest(unittest.TestCase):
    def test_paired_cli_and_original_trials(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'study.json'
            args = [str(path), '--seed', '66000000', '--runs', '1', '--workers', '2']
            with redirect_stdout(io.StringIO()) as output:
                main(args)
            raw = path.read_bytes()
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                main(args)
            self.assertEqual(raw, path.read_bytes())
        report = json.loads(raw)
        self.assertFalse(report['formal'])
        self.assertEqual(json.loads(output.getvalue()), report['summary'])
        for scenario, seed in [('normal', 66000000), ('missing', 66001000)]:
            with self.subTest(scenario=scenario):
                pair, = report['trials'][scenario]
                self.assertEqual(pair['seed'], seed)
                self.assertEqual(set(pair['fits']), {'0', '1', '4'})
                baseline = trial((seed, 240, 100, '2pl', scenario, 61))
                self.assertEqual(pair['fits']['0'], baseline)
                y, theta, b, a = generate(seed, 240, 100, '2pl', scenario)
                self.assertEqual(pair['excluded_indices'], [])
                y = np.asfortranarray(y)
                for penalty in (1, 4):
                    row = pair['fits'][str(penalty)]
                    summary = report['summary'][scenario][str(penalty)]
                    est = fit(y, '2pl', 61, regularization=penalty)
                    self.assertEqual(summary['boundary_items'], int(est.boundary.sum()))
                    self.assertEqual(summary['boundary_rate'], float(est.boundary.any()))
                    self.assertEqual(summary['stable'], float(row['stable']))
                    ability, _, se = est.ability(y)
                    b_se, loga_se = np.split(np.sqrt(est.covariance.diagonal()), 2)
                    for key, errors, uncertainty in [('theta', ability-theta, se), ('b', est.b-b, b_se),
                                                      ('loga', np.log(est.a/a), loga_se)]:
                        self.assertAlmostEqual(row[key]['sse'], float(errors@errors))
                        self.assertEqual(summary[key]['n'], len(errors))
                        self.assertAlmostEqual(summary[key]['rmse'], np.sqrt(np.mean(errors**2)))
                        self.assertEqual(summary[key]['coverage'], np.mean(abs(errors) <= 1.96*uncertainty))

    def test_missing_estimates_remain_in_denominators(self):
        y, theta, b, a = generate(73, 240, 100, '2pl', 'normal')
        y[:, 12:40] = 0
        y[:, 40:70] = 1
        y[:, 70:] = np.nan
        pair = paired_fit(73, y, theta, b, a)
        self.assertEqual(pair['excluded_indices'], list(range(12, 100)))
        self.assertTrue(all(row['excluded'] == 88 for row in pair['fits'].values()))
        partial = pair['fits']['4']
        y, theta, b, a = generate(74, 240, 100, '2pl', 'normal')
        y[:, 2:] = np.nan
        skipped = paired_fit(74, y, theta, b, a)['fits']['4']
        summary = recovery([partial, skipped], 'normal')
        self.assertEqual(summary['repetitions'], 2)
        self.assertEqual(summary['usable'], 1)
        self.assertEqual(summary['stable'], partial['stable']/2)
        self.assertEqual(summary['excluded'], 88+98)
        self.assertEqual(summary['boundary_unavailable'], 1)
        for key, n, available in [('theta', 480, 240), ('b', 200, 12), ('loga', 200, 12)]:
            metric = summary[key]
            self.assertEqual(metric['n'], n)
            self.assertEqual(metric['unavailable'], n-available)
            self.assertEqual(metric['coverage'], partial[key]['covered']/n)
            self.assertIsNone(metric['rmse'])
            self.assertAlmostEqual(metric['available_rmse'], np.sqrt(partial[key]['sse']/available))
        empty = recovery([skipped], 'normal')
        self.assertEqual(empty['b']['coverage'], 0)
        self.assertIsNone(empty['b']['available_rmse'])
        json.dumps(empty, allow_nan=False)
