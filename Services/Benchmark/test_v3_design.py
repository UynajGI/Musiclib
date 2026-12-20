import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.v3.design import pool
from Services.Benchmark.v3.reproduce import differences


class DesignTest(unittest.TestCase):
    def test_pooled_trials(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/'runs.json'
            subprocess.run([sys.executable, '-m', 'Services.Benchmark.v3.simulate', str(path), '--model','rasch',
                            '--runs','2','--models','30','--items','10','--workers','2'], check=True, capture_output=True)
            self.assertFalse(pool([path])[0]['complete'])
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                pool([path, path])

    def test_tolerance_excludes_discrete_fields(self):
        self.assertEqual(list(differences([1., 1], [1.00005, 0], 1e-4, 'x')), ['x/1'])
        self.assertEqual(list(differences([1., 1], [1.00005, 1], 1e-6, 'x')), ['x/0'])
