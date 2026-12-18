from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, audit_generator, current, evidence_coverage,
                               solve, verify_plan)
from Services.Composer.generator_check import midi, recheck
from Services.Composer.generator_proof import replay_generator


def variation():
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 72)})
    plan = plan.line('x', [Note(60), Note(62), Note(64), Note(67),
                           Note([67, 69]), Note([63, 65], '1/2'), Note([62, 64], '1/2'),
                           Note([64, 66]), Note([67, 69])])
    return plan.develop('x', (0, 4), at=4, anchors=[(3, 0), (0, 2), (2, 3), (3, 4)], transpose=2)


class Development(unittest.TestCase):
    def test_recombine_and_edit(self):
        plan = variation()
        for propagate in (True, False):
            result = solve(Plan.restore(plan.data), propagate=propagate, max_solutions=None)
            self.assertEqual(len(result.candidates), 2)
            self.assertEqual({tuple(map(midi, c.score['voices'][0][4:])) for c in result.candidates},
                             {(69, k, 62, 66, 69) for k in (63, 65)})
        parent = result.candidates[0]
        selection = result.select(parent)
        project = selection.commit()
        self.assertEqual(replay_generator(current(project), None)['program'], 'passed')
        edit = selection.reopen(part='x', beats=(5, 6), fields=['pitch'])
        child = solve(edit, max_solutions=None)
        self.assertEqual(len(child.candidates), 2)
        score = deepcopy(parent.score)
        score['voices'][0][6]['pitch']['alter'] += 2
        full = verify_plan(edit, score, parent.harmony)
        self.assertEqual(recheck(edit, score, parent.harmony)['report'], full)
        self.assertIn('motive', {r['kind'] for r in full['violations']})
        coverage = evidence_coverage(plan, score, parent.harmony)
        row, = [r for r in coverage['rules'] if r['rule']['kind'] == 'motive']
        self.assertFalse(row['truth'])
        self.assertEqual(len(row['instances'][0]['anchors']), 4)

    def test_rest_invalid_indices_and_reversal(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 2)], parts={'x': (60, 72)})
        plan = plan.line('x', [Note(60), Rest(), Note(64), Note([60, 64], 2), Note([64, 68])])
        for anchors in ([], [[-1, 0]], [(False, 0)], [(1, 0), (2, 0)], [(1,)], '1'):
            with self.assertRaisesRegex(ValueError, 'anchors'):
                plan.develop('x', (0, 3), at=3, anchors=anchors)
        for anchors in ([(1, 0)], [(3, 0)], [(2, 2)]):
            self.assertFalse(solve(plan.develop('x', (0, 3), at=3, anchors=anchors)).feasible)
        mapped = plan.develop('x', (0, 3), at=3, anchors=[(0, 0), (2, 1)], reverse=True, axis=64)
        candidate, = solve(mapped, max_solutions=None).candidates
        self.assertEqual(list(map(midi, candidate.score['voices'][0][3:])), [64, 68])
        self.assertFalse(solve(plan.develop('x', (0, 3), at=3)).feasible)

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_motive_kernel(self):
        plan = variation()
        candidate = solve(plan).candidates[0]
        with TemporaryDirectory() as directory:
            for i in (0, 1):
                score = deepcopy(candidate.score)
                score['voices'][0][6]['pitch']['alter'] += i
                cert = audit_generator(plan, score, candidate.harmony, Path(directory) / f'Anchors{i}.lean',
                                       Path(os.environ['COMPOSER_LEAN_ROOT']))
                self.assertIn('ComposerProof.motive_0_checked', cert['axioms'])
                self.assertEqual(cert['program'], 'failed' if i else 'passed')
