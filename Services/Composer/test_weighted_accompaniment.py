from fractions import Fraction
import json
import unittest

from Services.Composer import Plan, solve, verify_plan, weighted_accompaniment
from Services.Composer.weighted_accompaniment import accompaniment_style, styled_accompaniment


class WeightedAccompanimentTests(unittest.TestCase):
    def realize(self, plan):
        result = solve(plan, seed=37, max_solutions=1, timeout_ms=5000)
        self.assertTrue(result.feasible, result.record['status'])
        candidate = result.candidates[0]
        self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')
        return candidate.score['voices']

    def test_style_preserves_existing_material_and_rejects_overwrite(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={'bass': (36, 47), 'a': (60, 71), 'kit': (35, 81), 'rim': (35, 81), 'solo': (72, 83)})
        base = base.lead_sheet([(4, 'I')]).accompany('solo', 'bass', pattern=[1])
        args = ('bass', ['a'], ['kit', 'rim'])
        plan, _ = styled_accompaniment(base, *args, style='swing', seed=13)
        self.assertEqual(plan.data['lines']['solo'], base.data['lines']['solo'])
        self.assertEqual(plan.data['drum_parts'], ['kit', 'rim'])
        with self.assertRaisesRegex(ValueError, 'already has material'):
            styled_accompaniment(plan, *args, style='bossa', seed=13)

    def test_drum_downbeats_with_harmony(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)], parts={'kit': (35, 81), 'bass': (43, 48)})
        plan = plan.progression([(4, 'V'), (4, 'I')]).accompany('bass', 'bass', pattern=[1])
        plan, _ = weighted_accompaniment(plan, 'kit', 'drums', [(1, [(51, 2), 42, 38])], seed=17)
        kit, bass = self.realize(Plan.restore(plan.data))
        self.assertEqual([e['duration'] for e in kit], [[2, 1], [1, 1], [1, 1]] * 2)
        self.assertEqual([e['pitch']['letter'] for e in bass], ['G', 'C'])

    def test_harmonic_spans_and_replay(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
                    parts={'bass': (36, 47), 'a': (60, 71), 'b': (60, 71), 'kit': (35, 81)})
        plan = plan.progression([(1, 'I'), (5, 'IV'), (2, 'V')], functional=False)
        for voices, style, key in [('bass', 'bass', 1), (['a', 'b'], 'chord', 1), ('kit', 'drums', 51)]:
            options = [(3, [(key, Fraction(2, 3)), (key, [1, 3])]), (1, [key, key])]
            updated, record = weighted_accompaniment(plan, voices, style, options, seed=7, sampling_unit='harmony')
            saved = json.loads(json.dumps(record))
            replay, repeated = weighted_accompaniment(plan, saved['voices'], saved['style'],
                                                     zip(saved['weights'], saved['patterns'], strict=True),
                                                     seed=saved['seed'], sampling_unit=saved['sampling_unit'])
            self.assertEqual(repeated, saved)
            self.assertEqual(replay.data, updated.data)
            self.assertEqual([c['index'] for c in saved['choices']], [0, 0, 1])
            self.assertEqual([c['start'] for c in saved['choices']], [[0, 1], [1, 1], [6, 1]])
            plan = updated
        for voice, letters in zip(self.realize(plan), ('CCFFGG', 'CCFFGG', 'EEAABB', 'DDDDDD'), strict=True):
            self.assertEqual([Fraction(*e['duration']) for e in voice],
                             [Fraction(n, 3) for n in (2, 1, 10, 5, 3, 3)])
            self.assertEqual(''.join(e['pitch']['letter'] for e in voice), letters)

    def test_local_chord_sampling_and_replay(self):
        from Services.Composer import current, reopen
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
                    parts={'x': (60, 71), 'y': (60, 71), 'bass': (36, 47)})
        plan = plan.progression([(1, 'I'), (5, 'IV7'), (2, 'I')], functional=False)
        plan = plan.accompany('bass', 'bass', pattern=[1])
        plan, _ = weighted_accompaniment(plan, ['x', 'y'], 'chord', [(1, [1])], seed=1, sampling_unit='harmony')
        result = solve(plan, max_solutions=1)
        selected = result.select(result.candidates[0])
        project = selected.commit()
        original = current(project)['score']['voices']
        edit = selected.reopen(part='x', beats=(1, 6), fields=['rhythm'])
        options = [(1, [3, 0, 1]), (3, [3, 0, 1, 1])]
        with self.assertRaisesRegex(ValueError, 'locked'):
            weighted_accompaniment(edit, ['x', 'y'], 'chord', options, seed=7, beats=(1, 6), sampling_unit='harmony')
        edit = reopen(edit, part='y', beats=(1, 6), fields=['rhythm'])
        updated, record = weighted_accompaniment(edit, ['x', 'y'], 'chord', options, seed=7,
                                                 beats=(1, 6), sampling_unit='harmony')
        saved = json.loads(json.dumps(record))
        replay, repeated = weighted_accompaniment(edit, saved['voices'], saved['style'],
                                                 zip(saved['weights'], saved['patterns'], strict=True),
                                                 seed=saved['seed'], beats=saved['beats'], sampling_unit='harmony')
        self.assertEqual((updated.data, record), (replay.data, repeated))
        choice, = record['choices']
        self.assertEqual((choice['slot'], choice['start'], choice['end']), (1, [1, 1], [6, 1]))
        result = solve(updated, max_solutions=1)
        result.select(result.candidates[0]).commit(project)
        changed = current(project)['score']['voices']
        self.assertEqual(original[2], changed[2])
        for part, before, after in zip(('x', 'y'), original[:2], changed[:2], strict=True):
            self.assertEqual(before[::2], [after[0], after[-1]])
            self.assertIsNone(after[2]['pitch'])
            self.assertEqual(updated.data['lines'][part][2]['origin'][0]['slot'], 1)
            self.assertEqual(sum(Fraction(*e['duration']) for e in after[1:-1]), 5)

    def test_drum_window_and_partial_unit(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'kit': (35, 81)})
        plan, _ = weighted_accompaniment(plan, 'kit', 'drums', [(1, [36, 38])], seed=1)
        result = solve(plan, max_solutions=1)
        selected = result.select(result.candidates[0])
        edit = selected.reopen(part='kit', beats=(4, 8), fields=['rhythm'])
        for beats, reason in [((4, 6), 'sampling units'), ((4, 7), 'cuts through'), ((0, 4), 'locked')]:
            with self.assertRaisesRegex(ValueError, reason):
                weighted_accompaniment(edit, 'kit', 'drums', [(1, [42])], seed=1, beats=beats)
        with self.assertRaisesRegex(ValueError, 'pitched'):
            weighted_accompaniment(edit, 'kit', 'bass', [(1, [1])], seed=1, beats=(4, 8))
        changed, record = weighted_accompaniment(edit, 'kit', 'drums', [(1, [42, 0, 51])], seed=1, beats=(4, 8))
        self.assertEqual(record['choices'][0]['bar'], 1)
        before, = selected.candidate.score['voices']
        after, = self.realize(changed)
        self.assertEqual(before[:2] + before[-2:], after[:2] + after[-2:])
        self.assertEqual([e['duration'] for e in after[2:-2]], [[4, 3]] * 3)

    def test_uniform_pattern_matches_accompany(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'kit': (35, 81), 'low': (36, 48)})
        base = base.progression([(1, 'I'), (3, 'IV')], functional=False)
        pattern = [0, 42, 51]
        expected = base.accompany('kit', 'drums', pattern=pattern)
        actual, record = weighted_accompaniment(base, 'kit', 'drums', [(1, pattern)], seed=57, sampling_unit='harmony')
        self.assertEqual(actual.data, expected.data)
        self.assertEqual(len(record['choices']), 2)
        with self.assertRaises(ValueError):
            weighted_accompaniment(base, 'kit', 'drums', [(1, pattern)], seed=1, sampling_unit='unknown')
        for units in ([1, 0], -1, 0.5, True):
            with self.subTest(units=units), self.assertRaises(ValueError):
                weighted_accompaniment(base, 'kit', 'drums', [(1, [(42, units)])], seed=1)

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

    def test_style_specific_accompaniment_replay_and_meter(self):
        for style in ('swing', 'bossa'):
            base = Plan(key='G major', meter=(4, 4), sections=[('A', 3)],
                        parts={'bass': (36, 47), 'root': (45, 69), 'third': (45, 69),
                               'fifth': (45, 69), 'seventh': (45, 69), 'ride': (35, 81), 'comp': (35, 81)})
            base = base.progression([(4, symbol) for symbol in ('ii7', 'V7', 'I7')], functional=False)
            plan, record = styled_accompaniment(base, 'bass', ['root', 'third', 'fifth', 'seventh'],
                                                ['ride', 'comp'], style=style, seed=54091)
            replay, repeated = styled_accompaniment(base, 'bass', ['root', 'third', 'fifth', 'seventh'],
                                                    ['ride', 'comp'], style=style, seed=54091)
            self.assertEqual((plan.data, record), (replay.data, repeated))
            self.assertEqual(record['style'], style)
            self.assertEqual([len(record['tracks'][part]['choices']) for part in record['tracks']], [3] * 4)
            self.assertEqual(plan.data['bars'], 3)
            self.assertEqual(record['tracks']['bass']['cycle'][0]['patterns'][0],
                             [[1, [3, 2]], [3, [1, 2]], [1, [3, 2]], [3, [1, 2]]]
                             if style == 'bossa' else
                             [[1, [1, 1]], [2, [1, 1]], [3, [1, 1]], [2, [1, 1]]])
            for role in record['tracks'].values():
                for phase in role['cycle']:
                    for pattern in phase['patterns']:
                        self.assertEqual(sum(Fraction(*units) for _, units in pattern), 4)
        with self.assertRaisesRegex(ValueError, 'swing or bossa'):
            accompaniment_style('latin')
        with self.assertRaisesRegex(ValueError, 'two percussion voices'):
            styled_accompaniment(base, 'bass', ['root'], ['ride'], style='bossa', seed=1)
        for meter, changes in [((3, 4), None), ((2, 2), None), ((8, 8), None), ((4, 4), {1: (2, 2)})]:
            with self.subTest(meter=meter, changes=changes), self.assertRaisesRegex(ValueError, '4/4 bars'):
                nonstandard = Plan(key='G major', meter=meter, meter_changes=changes, sections=[('A', 2)],
                                   parts={'bass': (36, 47), 'root': (45, 69), 'ride': (35, 81), 'comp': (35, 81)})
                styled_accompaniment(nonstandard, 'bass', ['root'], ['ride', 'comp'], style='swing', seed=1)

    def test_lead_sheet_bass_and_chord_membership(self):
        import os
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from Services.Composer import audit_generator, build_score
        from examples.composer_rule_matrix import rule_matrix

        base = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'bass': (36, 59)})
        slots = [(2, 'I'), (2, 'V')]
        plan = base.lead_sheet(slots)
        harmony = ['I', 'V']
        walking = build_score([[48, 52, 43, 47]])
        self.assertEqual(verify_plan(plan.progression(slots, functional=False), walking, harmony)['status'], 'failed')
        inverted = base.lead_sheet([(2, 'I@1'), (2, 'V')])
        self.assertIn(dict(kind='harmony_at', bar=0), verify_plan(inverted, walking, harmony)['violations'])
        for target, score, expected in [
                (plan, walking, [True, True]),
                (inverted, walking, [False, True]),
                (plan, build_score([[48, 53, 43, 47]]), [False, True]),
                (plan, build_score([[48, dict(pitch=52, duration=[2, 1]), 47]]), [True, False])]:
            with self.subTest(expected=expected), TemporaryDirectory() as tmp:
                harmony = [row['choices'][0] for row in target.data['track']]
                audit = None
                if root := os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit = audit_generator(target, score, harmony, Path(tmp) / 'Sheet.lean', Path(root))
                matrix = rule_matrix(target, score, harmony, audit=audit)
                self.assertEqual([c['truth'] for c in matrix['rows']['lead_sheet']['checks']], expected)
                self.assertEqual(matrix['compliance'], 'passed' if all(expected) else 'failed')
                self.assertFalse(matrix['unlinked_scope'] or matrix['unlinked_declarations'])
        with self.assertRaisesRegex(ValueError, 'lead sheet'):
            Plan.restore(dict(plan.data, functional=True))

    def test_style_changes_reproduce_from_records(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 2)],
                    parts={'bass': (36, 47), 'a': (60, 71), 'b': (60, 71), 'kit': (35, 81), 'rim': (35, 81)})
        plan = plan.progression([(4, 'I'), (4, 'V')], functional=False)
        for style in ('swing', 'bossa'):
            changed, record = styled_accompaniment(plan, 'bass', ['a', 'b'], ['kit', 'rim'], style=style, seed=17)
            saved = json.loads(json.dumps(record))
            replay, repeated = styled_accompaniment(plan, 'bass', ['a', 'b'], ['kit', 'rim'],
                                                    style=saved['style'], seed=saved['seed'])
            self.assertEqual((changed.data, record), (replay.data, repeated))
            self.assertEqual(saved['references'], record['references'])

    def test_invalid_alternatives_rejected_before_selection(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (35, 81), 'b': (35, 81)})
        for voices, style, alternatives in [('a', 'drums', []), ('a', 'bass', [(0, [1])]),
                                            ('a', 'drums', [(1, [42]), (1, [82])]),
                                            ('a', 'bass', [(1, [(1, 0)])]), ('a', 'bass', [(1, [True])]),
                                            (['a', 'b'], 'chord', [(1, [3])]), (['a', 'a'], 'chord', [(1, [1])])]:
            with self.subTest(voices=voices, style=style, alternatives=alternatives), self.assertRaises(ValueError):
                weighted_accompaniment(base, voices, style, alternatives, seed=1)
