from copy import deepcopy
import unittest

from Services.Composer import Note, Plan, enclose, solve, verify_plan
from Services.Composer.generator_check import midi
from examples.composer_enclosure_peer import CONTEXTS, PATTERNS, compose


class Enclosure(unittest.TestCase):
    def test_boundary_and_internal_enclosures(self):
        for pattern in PATTERNS.values():
            for context in CONTEXTS:
                for method in ('phrase', 'propose'):
                    with self.subTest(pattern=pattern, context=context, method=method):
                        result = compose(context, pattern, method, seed=2)
                        i = pattern.split().index('A8')
                        a, b, target = [k for k, _ in result['events'][i-1:i+2]]
                        self.assertEqual((a-target, b-target), (1, -1))

    def test_across_bars(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
                    parts={'lead': (55, 76), 'bass': (36, 43)})
        plan = plan.progression([(4, 'I'), (4, 'ii')], functional=False).line('bass', [Note(36, 4), Note(38, 4)])
        plan = enclose(plan, 'lead', 'A', prefix=[('R', 3)], suffix=[('S', 2)],
                       durations=('1/2', '1/2', 2), direction=-1, distances=(2, 1))
        candidate, = solve(plan, max_solutions=1).candidates
        a, b, target = map(midi, candidate.score['voices'][0][1:4])
        self.assertEqual((a-target, b-target), (-2, 1))
        self.assertIn(target % 12, (2, 5, 9))
        for index in (1, 2):
            changed = deepcopy(candidate.score)
            changed['voices'][0][index]['pitch']['alter'] += 1
            self.assertNotEqual(verify_plan(plan, changed, candidate.harmony)['status'], 'passed')

    def test_invalid_or_impossible(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={'lead': (60, 61), 'bass': (36, 43)})
        plan = plan.progression([(4, 'I')], functional=False).line('bass', [Note(36, 4)])
        options = dict(prefix=[], suffix=[], durations=(1, 1, 2), direction=1)
        for change in (dict(direction=True), dict(distances=(0, 2)), dict(prefix=[('A', 1)]),
                       dict(durations=(1, 1, 1)), dict(durations=(0, 1, 3)), dict(method='soft')):
            with self.assertRaises(ValueError):
                enclose(plan, 'lead', 'A', **dict(options, **change))
        self.assertFalse(solve(enclose(plan, 'lead', 'A', **options)).feasible)
