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
            from Services.Benchmark.v3.human import blind_cases, schedule
            records, tasks, runs, calibration = replay(root, binding)
            result = build(records, tasks, runs, calibration, {})
            cases = blind_cases(records, runs)
            assignments = schedule(cases, {'a','b','c','d','e'}, 12)
            for pair in {tuple(sorted((r['left'], r['right']))) for r in assignments}:
                rows = [r for r in assignments if {r['left'], r['right']} == set(pair)]
                self.assertEqual(len(rows), 5)
                self.assertIn(sum(r['left']==pair[0] for r in rows), (2,3))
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
