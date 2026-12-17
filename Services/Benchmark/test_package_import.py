"""Package import and real Composer/IO execution checks."""

import subprocess
import sys
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


class PackageImportIntegration(unittest.TestCase):
    def test_package_import_and_real_score_run(self):
        program = """
from Services.Benchmark import audit_candidate, make_task
from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan
plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
            parts={'lead': (60, 72), 'bass': (48, 60)}).progression([(2, 'I')])
task = make_task('import-run', 'constrained_generation', plan,
                 source_group='import-run', split='train', rules=['range'], harmony=['I'],
                 training_allowed=True)
score = build_score([[64, 67], [48, 48]])
result = audit_candidate(task, score)
assert result.parseable and result.reward == 1.0, result.to_dict()
"""
        subprocess.run([sys.executable, '-c', program], cwd=ROOT, check=True,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


if __name__ == '__main__':
    unittest.main()
