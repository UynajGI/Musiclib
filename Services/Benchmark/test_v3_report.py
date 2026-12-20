import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.v3.bank import synthetic
from Services.Benchmark.v3.human import alpha, experts, listening
from Services.Benchmark.v3.pilot import replay, start, save
from Services.Benchmark.v3.report import build


class ReportTest(unittest.TestCase):
    def test_insufficient_without_external_evidence(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'run'
            binding = start(root, synthetic(10, 103), 103)
            result = build(*replay(root, binding), {})
            save(root/'report.json', result)
            self.assertFalse(result['eligible'])
            self.assertEqual(len(result['dimensions']), 10)
            self.assertEqual(len(result['controls']['counts']), 10)
            self.assertEqual(result['controls']['missed_single'], 0)
            self.assertEqual(result['controls']['inequivalent'], 0)
            self.assertEqual(result['dimensions']['D3']['status'], '证据不足')
            self.assertIsNone(result['dimensions']['D1']['metrics']['experts'])

    def test_reject_unidentified_judgments(self):
        self.assertIsNone(alpha([]))
        with self.assertRaises(ValueError):
            experts(dict(panel=[], judgments=[dict(case='unknown')]), {})
        with self.assertRaises(ValueError):
            listening(dict(panel=[], render=None), {}, 100, 1)
