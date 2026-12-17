from fractions import Fraction
import unittest

from Services.Composer import Plan, solve, verify_plan, weighted_accompaniment


class WeightedAccompanimentTests(unittest.TestCase):
    def realize(self, plan):
        result = solve(plan, seed=37, max_solutions=1, timeout_ms=5000)
        self.assertTrue(result.feasible, result.record['status'])
        candidate = result.candidates[0]
        self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')
        return candidate.score['voices']

    def test_drum_downbeats_with_harmony(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)], parts={'kit': (35, 81), 'bass': (43, 48)})
        plan = plan.progression([(4, 'V'), (4, 'I')]).accompany('bass', 'bass', pattern=[1])
        plan, _ = weighted_accompaniment(plan, 'kit', 'drums', [(1, [(51, 2), 42, 38])], seed=17)
        kit, bass = self.realize(Plan.restore(plan.data))
        self.assertEqual([e['duration'] for e in kit], [[2, 1], [1, 1], [1, 1]] * 2)
        self.assertEqual([e['pitch']['letter'] for e in bass], ['G', 'C'])

    def test_meter_and_seed(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 3)], meter_changes={1: (3, 4), 2: (4, 4)},
                    parts={'kit': (35, 81)})
        alternatives = [(3, [(42, 2), 51]), (1, [35, 0, 42])]
        def sample(seed):
            return weighted_accompaniment(base, 'kit', 'drums', alternatives, seed=seed)
        plan, record = sample(7)
        replay, same = sample(7)
        self.assertEqual((plan.data, record), (replay.data, same))
        self.assertNotEqual(plan.data, sample(0)[0].data)
        self.assertEqual([c['index'] for c in record['choices']], [0, 0, 1])
        voice, = self.realize(plan)
        self.assertEqual([Fraction(*e['duration']) for e in voice],
                         [Fraction(4, 3), Fraction(2, 3), 2, 1] + [Fraction(4, 3)] * 3)
        self.assertEqual([e['pitch'] is None for e in voice], [False] * 5 + [True, False])
        self.assertEqual([e['pitch']['letter'] for e in voice if e['pitch']], ['F', 'D', 'F', 'D', 'B', 'F'])

    def test_shared_chord_rhythm_and_changing_harmony(self):
        voices = ['a', 'b', 'c']
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
                    parts={'low': (36, 47), **{v: (60, 71) for v in voices}})
        plan = plan.progression([(2, 'I'), (2, 'IV'), (4, 'V')], functional=False)
        plan, _ = weighted_accompaniment(plan, 'low', 'bass', [(1, [1, 1])], seed=3)
        plan, record = weighted_accompaniment(plan, voices, 'chord', [(1, [1, 1]), (1, [1, 0, 1, 0])], seed=7)
        self.assertEqual([c['index'] for c in record['choices']], [1, 0])
        bass, *chords = self.realize(plan)
        self.assertEqual([e['pitch']['letter'] for e in bass], list('CFGG'))
        for voice, letters in zip(chords, ['CFGG', 'EABB', 'GCDD'], strict=True):
            self.assertEqual([e['pitch'] is None for e in voice], [False, True, False, True, False, False])
            self.assertEqual([e['pitch']['letter'] for e in voice if e['pitch']], list(letters))

    def test_invalid_alternatives_rejected_before_selection(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (35, 81), 'b': (35, 81)})
        for voices, style, alternatives in [('a', 'drums', []), ('a', 'bass', [(0, [1])]),
                                            ('a', 'drums', [(1, [42]), (1, [82])]),
                                            ('a', 'bass', [(1, [(1, 0)])]), ('a', 'bass', [(1, [True])]),
                                            (['a', 'b'], 'chord', [(1, [3])]), (['a', 'a'], 'chord', [(1, [1])])]:
            with self.subTest(voices=voices, style=style, alternatives=alternatives), self.assertRaises(ValueError):
                weighted_accompaniment(base, voices, style, alternatives, seed=1)
