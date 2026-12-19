import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples.composer_style_peer import CONTEXTS
from examples.composer_style_timing import METHODS, parse_records, quantiles, run_process, sample, summary


class StyleTiming(unittest.TestCase):
    def test_direct_and_solver_use_the_same_draws_and_pitch_classes(self):
        def signature(row):
            return [(part, tick, key if part == 'drums' else key % 12, duration, velocity)
                    for part, tick, key, duration, velocity in row['events']]

        for style in ('swing', 'bossa'):
            for key, context in CONTEXTS.items():
                with self.subTest(style=style, key=key):
                    direct = sample('direct', style, context, 7)
                    solved = sample('solve', style, context, 7)
                    self.assertEqual(direct['draws'], solved['draws'])
                    self.assertEqual(signature(direct), signature(solved))
                    for row in (direct, solved):
                        self.assertEqual(row['total_ns'], row['model_ns']+row['render_ns']+row['encode_ns'])
                        checked, = parse_records(['timed='+json.dumps(row)], context, 7, 1, None)
                        self.assertEqual(checked['status'], 'feasible')

    def test_failed_partial_and_invalid_output_stays_in_denominator(self):
        records = parse_records(['timed={"seed":4,"error":"failed"}', 'timed={"seed":6}'],
                                CONTEXTS['C'], 4, 4, 'timeout')
        self.assertEqual([r['seed'] for r in records], [4, 5, 6, 7])
        self.assertEqual([r['status'] for r in records], ['failed', 'invalid', 'timeout', 'not_run'])
        result = summary([dict(records=records, process=dict(returncode=-9, timeout=True))])
        self.assertEqual((result['feasible'], result['requested'], result['process_failures']), (0, 4, 1))
        self.assertIsNone(result['sample']['total_ns']['p95'])
        self.assertEqual(quantiles(range(1, 21)), dict(n=20, median=10.5, p95=19))

    @unittest.skipUnless(sys.platform.startswith('linux'), 'requires Linux process accounting')
    def test_real_timeout_keeps_resource_usage(self):
        with TemporaryDirectory() as temp:
            result = run_process([sys.executable, '-c', 'import time; time.sleep(5)'], Path(temp), .05)
            self.assertTrue(result['timeout'])
            self.assertNotEqual(result['returncode'], 0)
            self.assertGreater(result['wall_ns'], 0)
            self.assertGreater(result['rss_kib'], 0)

    @unittest.skipUnless(os.getenv('I3_ROOT'), 'requires Impro-Visor and JDK 21')
    def test_full_driver_keeps_paired_seeds_and_partial_batches(self):
        with TemporaryDirectory() as temp:
            output = Path(temp)/'results'
            command = [sys.executable, '-m', 'examples.composer_style_timing', os.environ['I3_ROOT'], str(output),
                       '--count', '3', '--batch-size', '2', '--seed-start', '11']
            for name in ('java', 'javac', 'classpath', 'bossa', 'cpu'):
                command.extend(['--'+name, os.environ['I3_'+name.upper()]])
            subprocess.run(command, check=True, timeout=180)
            report = json.loads((output/'summary.json').read_text())
            for method in METHODS:
                result = report['methods'][method]
                self.assertEqual((result['requested'], result['feasible'], result['processes']), (12, 12, 8))
                self.assertGreater(result['batch']['rss_kib']['median'], 0)
                for key in CONTEXTS:
                    for style in ('swing', 'bossa'):
                        records = [row for seed in (11, 13) for row in json.loads(
                            (output/f'{style}-{key}-{method}-{seed}'/'batch.json').read_text())['records']]
                        self.assertEqual([row['seed'] for row in records], [11, 12, 13])


if __name__ == '__main__':
    unittest.main()
