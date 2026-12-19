from copy import deepcopy
import tracemalloc
import unittest

from Services.Composer import Note, Plan, enclose, solve, verify_plan
from Services.Composer.generator_check import midi
from examples.composer_enclosure_peer import CONTEXTS, PATTERNS, compose, melody, plan_for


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

    def test_timed_composition_matches_full_search(self):
        for pattern in PATTERNS.values():
            for method in ('approach', 'phrase', 'propose'):
                for seed, direction in ((0, 1), (1, -1)):
                    with self.subTest(pattern=pattern, method=method, seed=seed):
                        plan = plan_for('C,Dm', pattern, method, direction)
                        result = solve(plan, seed=seed, max_solutions=1, timeout_ms=3000)
                        candidate, = result.candidates
                        timings = {}
                        actual = compose('C,Dm', pattern, method, seed, timings_ns=timings)
                        self.assertEqual(actual, dict(seed=seed, direction=direction, score=candidate.score,
                                                      harmony=candidate.harmony, events=melody(candidate.score)))
                        self.assertEqual(set(timings), {'model', 'solve', 'verify'})
                        self.assertTrue(all(type(t) is int and t > 0 for t in timings.values()))

    def test_optional_memory_trace_preserves_search_and_caller_trace(self):
        plan = plan_for('G,C', PATTERNS['boundary'], 'phrase', 1)
        tracing = tracemalloc.is_tracing()
        reference = solve(plan, max_solutions=1)
        self.assertGreater(reference.metrics['peak_bytes'], 0)
        self.assertEqual(tracemalloc.is_tracing(), tracing)
        result = solve(plan, max_solutions=1, trace_memory=False)
        self.assertEqual(tracemalloc.is_tracing(), tracing)
        self.assertIsNone(result.metrics['peak_bytes'])
        self.assertEqual(result.record, reference.record)
        self.assertEqual(result.candidates, reference.candidates)
        if not tracing:
            tracemalloc.start()
        try:
            external = solve(plan, max_solutions=1, trace_memory=False)
            self.assertTrue(tracemalloc.is_tracing())
            self.assertIsNone(external.metrics['peak_bytes'])
        finally:
            if not tracing:
                tracemalloc.stop()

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
