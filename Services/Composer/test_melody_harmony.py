import unittest

from Services.Composer import Note, Plan, harmonise, music_rule


def plan(notes, choices):
    source = Plan(key='C major', meter=(4, 4), sections=[('A', len(choices))], parts={'line': (48, 84)})
    source = source.line('line', [Note(p, d) for p, d in notes])
    return source.progression([(4, domain) for domain in choices], functional=False)


class MelodyHarmony(unittest.TestCase):
    def test_fixed_melody(self):
        notes = [(60, 3), (62, 1), (64, 2), (62, 1), (60, 1), (59, 3), (62, 1), (60, 4)]
        source = plan(notes, [('I', 'ii', 'iii', 'IV', 'V', 'V7', 'vi')] * 4)
        self.assertCountEqual(harmonise(source), [('I', 'I', 'V', 'I'), ('I', 'I', 'V7', 'I')])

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
