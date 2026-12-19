import os
from pathlib import Path
import sys
import unittest

from examples.composer_fux_peer import CANTUS, measure, python_command, statistics


ROOT = Path(__file__).resolve().parents[2]
ORIGINAL = 'e87b05d6858dba3f9bccf900d626999a105dffdd494c6d34603dbdfa993af2b2'


@unittest.skipUnless(hasattr(os, 'pidfd_open'), 'requires Linux pidfd_open and wait4')
class FuxPeer(unittest.TestCase):
    def test_complete_subprocess_outputs(self):
        cases = [
            (CANTUS, 151),
            ([62, 65, 64, 62, 65, 67, 69, 67, 65, 64, 62], 182),
            ([62, 65, 64, 65, 67, 65, 69, 67, 65, 64, 62], 239),
        ]
        for cantus, count in cases:
            with self.subTest(cantus=cantus):
                self.check_case(cantus, count)

    def check_case(self, cantus, count):
        score, expected = measure(python_command('score', cantus), ROOT, None, 180, cantus)
        self.assertEqual(score['status'], 'ok', score)
        self.assertEqual(score['count'], count)
        if cantus == CANTUS:
            self.assertEqual(score['solutions_sha256'], ORIGINAL)
        rounds = []
        for _ in range(2):
            pitch, rows = measure(python_command('pitch', cantus), ROOT, None, 30, cantus)
            self.assertEqual(pitch['status'], 'ok', pitch)
            self.assertEqual(pitch['solutions_sha256'], score['solutions_sha256'])
            self.assertEqual(rows, expected)
            self.assertEqual(pitch['output_bytes'], count * 11 * 3)
            self.assertGreater(pitch['seconds'], 0)
            self.assertGreater(pitch['peak_rss_kib'], 0)
            rounds.append(dict(pitch=pitch, matched=rows == expected))
        summary = statistics(rounds, 'pitch')
        times = [pair['pitch']['seconds'] for pair in rounds]
        self.assertEqual(summary['matched'], 2)
        self.assertEqual(summary['median_seconds'], sum(times) / 2)
        self.assertEqual(summary['p95_seconds'], max(times))

    def test_timeout_kept_in_denominator(self):
        command = [sys.executable, '-c', 'import time; time.sleep(30)']
        record, rows = measure(command, ROOT, None, 0.1, CANTUS)
        self.assertIsNone(rows)
        self.assertEqual(record['status'], 'timeout')
        self.assertLess(record['returncode'], 0)
        self.assertGreater(record['peak_rss_kib'], 0)
        summary = statistics([dict(pitch=record, matched=False)], 'pitch')
        self.assertEqual(summary['timeouts'], 1)
        self.assertEqual(summary['attempts'], 1)
        self.assertEqual(summary['matched'], 0)
        self.assertIsNone(summary['median_seconds'])
        self.assertIsNone(summary['p95_seconds'])

    def test_incomplete_or_failed_output(self):
        for code, status in [('print(62)', 'invalid'), ('print("x")', 'invalid'),
                             ('raise SystemExit(3)', 'failed')]:
            with self.subTest(code=code):
                record, rows = measure([sys.executable, '-c', code], ROOT, None, 30, CANTUS)
                self.assertEqual(record['status'], status)
                self.assertIsNone(rows)
                self.assertNotIn('solutions_sha256', record)
