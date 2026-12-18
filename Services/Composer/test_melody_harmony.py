import unittest

from Services.Composer import Note, Plan, Rest, bass_on_root, harmonise, harmony_at, music_rule, reopen, solve
from Services.Composer.melody_harmony import harmonised_plans


def plan(notes, choices):
    source = Plan(key='C major', meter=(4, 4), sections=[('A', len(choices))], parts={'line': (48, 84)})
    source = source.line('line', [Note(p, d) for p, d in notes])
    return source.progression([(4, domain) for domain in choices], functional=False)


class MelodyHarmony(unittest.TestCase):
    def test_fixed_melody(self):
        notes = [(60, 3), (62, 1), (64, 2), (62, 1), (60, 1), (59, 3), (62, 1), (60, 4)]
        source = plan(notes, [('I', 'ii', 'iii', 'IV', 'V', 'V7', 'vi')] * 4)
        self.assertCountEqual(harmonise(source), [('I', 'I', 'V', 'I'), ('I', 'I', 'V7', 'I')])
        ensemble = Plan(key='C major', meter=(4, 4), sections=[('A', 4)],
                        parts={'line': (48, 84), 'bass': (36, 47)})
        ensemble = ensemble.line('line', [Note(p, d) for p, d in notes]).progression(
            [(4, row['choices']) for row in source.data['track']], functional=False)
        self.assertEqual([tuple(row['choices'][0] for row in candidate.data['track'])
                          for candidate in harmonised_plans(ensemble, melody='line')], list(harmonise(source)))

    def test_auxiliary_and_consecutive_nonchord_notes(self):
        auxiliary = plan([(60, 3), (62, 1), (60, 4)], ['I', 'I'])
        self.assertEqual(list(harmonise(auxiliary)), [('I', 'I')])
        consecutive = plan([(64, 3), (65, 1), (67, 1), (69, 3), (64, 4)], ['I', 'vi', 'I'])
        self.assertEqual(list(harmonise(consecutive)), [])

    def test_seventh_resolution(self):
        valid = plan([(60, 4), (67, 4), (67, 4), (60, 4)], ['I', 'V7', 'V7', 'I'])
        self.assertEqual(list(harmonise(valid)), [('I', 'V7', 'V7', 'I')])
        wrong = plan([(60, 4), (67, 4), (65, 4), (60, 4)], ['I', 'V7', 'IV', 'I'])
        self.assertEqual(list(harmonise(wrong)), [])

    def test_common_tone_and_outer_roots(self):
        disjoint = plan([(60, 4), (62, 4), (60, 4)], ['I', 'ii', 'I'])
        self.assertEqual(list(harmonise(disjoint)), [])
        different_roots = plan([(60, 4), (60, 4)], ['I', 'IV'])
        self.assertEqual(list(harmonise(different_roots)), [])

    def test_reject_unsupported_constraints(self):
        melody = plan([(60, 4)], ['I'])
        restricted = melody.require(music_rule('fixed', 'pitch', 'line', allowed=[64]))
        for source in (restricted, melody.progression([(4, 'I')])):
            with self.assertRaisesRegex(ValueError, 'additional constraints'):
                list(harmonise(source))
        with self.assertRaisesRegex(ValueError, 'part range'):
            list(harmonise(plan([(36, 4)], ['I'])))

    def test_reject_out_of_domain(self):
        with self.assertRaisesRegex(ValueError, 'diatonic'):
            list(harmonise(plan([(61, 4)], ['I'])))
        with self.assertRaisesRegex(ValueError, 'note-aligned'):
            list(harmonise(plan([(60, 8)], ['I', 'I'])))
        with self.assertRaisesRegex(ValueError, 'triads'):
            list(harmonise(plan([(60, 4)], ['I7'])))


class HarmonisedPlans(unittest.TestCase):
    def setUp(self):
        self.base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                         parts={'bass': (48, 55), 'lead': (60, 72)})
        self.source = self.base.line('lead', [Note(60, 4)]).progression([(4, ['IV', 'I'])])

    def test_solve_preserves_meter_and_other_constraints(self):
        source = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 2)],
                      parts={'bass': (48, 55), 'lead': (60, 72)}, pickup=1, meter_changes={1: (3, 4)})
        source = source.line('lead', [Note(60, 1), Note(65, 3), Note(60, 3)]).lock('lead', ['pitch'])
        source = source.progression([(1, ['I', 'IV']), (3, ['ii', 'IV']), (3, 'I')], cadence='plagal')
        source = source.require(bass_on_root())
        original = source.data
        fixed, = harmonised_plans(source, melody='lead')
        symbols = ['I', 'IV', 'I']
        track = [dict(row, choices=[s]) for row, s in zip(original['track'], symbols, strict=True)]
        self.assertEqual(fixed.data, dict(original, track=track, chords=['I', 'IV']))
        result = solve(fixed, max_solutions=1)
        self.assertTrue(result.feasible)
        candidate = result.candidates[0]
        self.assertEqual(candidate.harmony, symbols)
        self.assertEqual(candidate.evidence['status'], 'passed')
        self.assertEqual([e['pitch'] for e in candidate.score['voices'][1]],
                         [e['pitch'] for e in original['lines']['lead']])
        self.assertEqual(source.data, original)

    def test_other_parts_can_rule_out_a_candidate(self):
        source = self.source.require(music_rule('fixed', 'pitch', 'bass', allowed=[48]))
        fourth, tonic = harmonised_plans(source, melody='lead')
        self.assertEqual(fourth.data['chords'], ['IV'])
        self.assertFalse(solve(fourth).feasible)
        self.assertEqual(solve(tonic).candidates[0].harmony, ['I'])
        with self.assertRaises(ValueError):
            list(harmonise(source))

    def test_existing_choices_and_revision_windows(self):
        restricted = self.source.require(harmony_at([0]) == ['IV'])
        fixed, = harmonised_plans(restricted, melody='lead')
        self.assertEqual(fixed.data['chords'], ['IV'])
        self.assertEqual(fixed.data['controls'], restricted.data['controls'])
        conflict = restricted.require(harmony_at([0]) == ['I'])
        self.assertEqual(list(harmonised_plans(conflict, melody='lead')), [])
        result = solve(self.source, max_solutions=1)
        parent = result.candidates[0]
        partial = result.select(parent).reopen(part='bass', beats=(0, 2), fields=['harmony'])
        frozen, = harmonised_plans(partial, melody='lead')
        self.assertEqual(frozen.data['chords'], parent.harmony)
        self.assertEqual(frozen.data['edit'], partial.data['edit'])
        writable = reopen(partial, part='bass', beats=(0, 4), fields=['harmony'])
        self.assertEqual([p.data['chords'] for p in harmonised_plans(writable, melody='lead')], [['IV'], ['I']])

    def test_lazy_paths(self):
        source = Plan(key='C major', meter=(4, 4), sections=[('A', 32)], parts=self.base.data['parts'])
        source = source.line('lead', [Note(60, 4)] * 32).progression([(4, ['I', 'IV'])] * 31 + [(4, 'IV')])
        first = next(harmonised_plans(source, melody='lead'))
        self.assertEqual([row['choices'] for row in first.data['track']], [['IV']] + [['I']] * 30 + [['IV']])

    def test_reject_unsupported_melodies_and_tracks(self):
        for name in ('missing', 'bass'):
            with self.assertRaises(ValueError):
                list(harmonised_plans(self.source, melody=name))
        track = self.base.progression([(4, 'I')])
        for event in (Rest(4), Note((60, 64), 4), Note(61, 4), Note(48, 4)):
            with self.assertRaises(ValueError):
                list(harmonised_plans(track.line('lead', [event]), melody='lead'))
        line = self.base.line('lead', [Note(60, 4)])
        for source in (line, track.drum_line('lead', [Note(60, 4)]), line.progression([(2, 'I'), (2, 'I')]),
                       line.progression([(4, 'I')], keys={'A': 'G major'}),
                       line.progression([(4, ['I', 'I7'])]).require(harmony_at([0]) == ['I'])):
            with self.assertRaises(ValueError):
                list(harmonised_plans(source, melody='lead'))
