from copy import deepcopy
from fractions import Fraction
import unittest

from Services.Composer import Note, Plan, bass_on_root, harmony_at, music_rule, solve
from Services.Composer.generator_check import midi
from Services.Composer.lsystem import Motif, apply_motifs, harmonize_motifs, parallel_rewrite
from examples.composer_lsystem_peer import check, compare_generations, rewrite


class LSystemTests(unittest.TestCase):
    def test_parallel(self):
        rules = {'a': 'ab', 'b': 'a'}
        rows = parallel_rewrite('b', rules.__getitem__, 4)
        self.assertEqual([''.join(s) for s in rows], ['b', 'a', 'ab', 'aba', 'abaab'])
        with self.assertRaises(ValueError):
            parallel_rewrite('b', rules.__getitem__, 4, max_symbols=4)
        with self.assertRaises(ValueError):
            parallel_rewrite('a', rules.__getitem__, -1)

    def test_score_and_transformations(self):
        rows = parallel_rewrite([Motif('down', 2, True), Motif('repeat', 3, False)], rewrite, 4)
        self.assertEqual([len(row) for row in rows], [2, 5, 12, 31, 79])
        for row in rows:
            score = harmonize_motifs(row)
            self.assertIsNotNone(score)
            check(row, score)
        self.assertIsNone(harmonize_motifs(rows[-1][::-1]))
        self.assertIsNone(harmonize_motifs(rows[2], pitch_range=(50, 59)))
        for name, index in [('notes', 0), ('notes', 1), ('chords', 2), ('chords', 4)]:
            corrupt = deepcopy(score)
            corrupt[name][0][index] += 24
            with self.assertRaises(ValueError):
                check(row, corrupt)
        with self.assertRaises(ValueError):
            compare_generations([[[2,2,0],[1,3,0]]])

    def test_custom_material(self):
        sequence = [Motif('repeat', 2, True), Motif('run', 5, False), Motif('up', 3, True)]
        score = harmonize_motifs(sequence, tonic=2, pitch_range=(52, 76))
        self.assertEqual(score['chords'][-1], [1, 2, 2, 44, 24])
        self.assertEqual(len(score['notes']), 16)
        self.assertTrue(all(52 <= p <= 76 for p, _, _ in score['notes']))
        with self.assertRaises(ValueError):
            harmonize_motifs(sequence, tonic=12)
        with self.assertRaises(ValueError):
            Motif('down', -2, True)


class ApplyMotifsTests(unittest.TestCase):
    def test_rewrite_to_polyphonic_plan(self):
        motifs = parallel_rewrite([Motif('down', 2, True)], rewrite, 1)[-1]
        material = harmonize_motifs(motifs)
        parts = ('a', 'b', 'c', 'd')
        source = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                      parts={**dict.fromkeys(parts, (48, 72)), 'held': (40, 40), 'bass': (36, 47)})
        source = source.line('held', [Note(40, 4, id='held-note')]).lock('held', ['pitch', 'duration'])
        source = source.require(bass_on_root())
        original = source.data
        fixed = apply_motifs(source, motifs, material, parts=parts, unit=Fraction(1, 19))
        self.assertEqual(source.data, original)
        self.assertEqual(fixed.data['lines']['held'], original['lines']['held'])
        for field in ('locks', 'controls', 'names', 'parts'):
            self.assertEqual(fixed.data[field], original[field])
        self.assertEqual(fixed.data['lines']['a'][0]['duration'], [8, 19])
        self.assertTrue(fixed.data['lines']['b'][0]['rest'])
        origin, = fixed.data['lines']['d'][-1]['origin']
        self.assertEqual(origin['chord'], material['chords'][0])
        self.assertEqual((origin['tick'], origin['onset']), (64, [64, 19]))
        self.assertEqual((origin['source'], origin['motif'], origin['kind'], origin['event'], origin['voice']),
                         ('harmonize_motifs', 2, 'repeat', 2, 3))
        result = solve(Plan.restore(fixed.data), max_solutions=1)
        self.assertTrue(result.feasible)
        candidate = result.candidates[0]
        self.assertEqual(candidate.harmony, ['I7'])
        self.assertEqual(candidate.evidence['status'], 'passed')
        voices = candidate.score['voices']
        self.assertEqual(voices[4][0]['id'], 'held-note')
        self.assertEqual(midi(voices[5][0]), 36)
        notes = []
        for line in voices[:4]:
            t = Fraction(0)
            for event in line:
                ticks = Fraction(*event['duration']) * 19
                if event['pitch'] is not None:
                    notes.append([midi(event), t, ticks])
                t += ticks
            self.assertEqual(t, 76)
        self.assertCountEqual(notes, material['notes'])
        with self.assertRaises(ValueError):
            apply_motifs(source, motifs, material, parts='a', unit=(1, 19))

    def test_pickup_and_existing_harmony(self):
        motifs = [Motif('run', 1, True)] * 3
        material = harmonize_motifs(motifs, tonic=2, pitch_range=(50, 74))
        source = Plan(key='D major', meter=(4, 4), pickup=1, meter_changes={1: (2, 4)},
                      sections=[('A', 2)], parts={'lead': (50, 74), 'bass': (36, 47)})
        source = source.progression([(1, ['I7', 'IV7'])] * 3, functional=False)
        source = source.require(harmony_at([1]) == ['IV7']).require(bass_on_root())
        fixed = apply_motifs(source, motifs, material, parts='lead', unit=(1, 4))
        self.assertEqual(fixed.boundaries, (0, 1, 3))
        self.assertEqual(fixed.data['controls'], source.data['controls'])
        self.assertEqual([row['choices'] for row in fixed.data['track']], [['I7'], ['IV7'], ['I7']])
        result = solve(fixed, max_solutions=1)
        self.assertTrue(result.feasible)
        self.assertEqual([midi(e) for e in result.candidates[0].score['voices'][1]], [38, 43, 38])
        restricted = source.require(music_rule('fixed', 'pitch', 'bass', allowed=[38]))
        constrained = apply_motifs(restricted, motifs, material, parts=['lead'], unit=(1, 4))
        self.assertEqual(constrained.data['rules'], restricted.data['rules'])
        self.assertFalse(solve(constrained).feasible)

    def test_conflicts_and_invalid_material(self):
        motifs = [Motif('up', 2, True)]
        material = harmonize_motifs(motifs)
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': (48, 72)})
        result = solve(base, max_solutions=1)
        revision = result.select(result.candidates[0]).reopen(part='lead', beats=(0, 1), fields=['pitch'])
        for source in (base.line('lead', [Note(60, 4)]), base.rhythm('lead', [[4]]),
                       base.lock('lead', ['pitch']), revision, base.harmony(['I', 'V']),
                       base.progression([(4, 'IV7')]), base.progression([(2, 'I7')] * 2),
                       base.require(harmony_at([0]) == ['V7'])):
            original = source.data
            with self.assertRaises(ValueError):
                apply_motifs(source, motifs, material, parts='lead', unit=(1, 4))
            self.assertEqual(source.data, original)
        for unit in (0, True, 0.25, (1, 3)):
            with self.assertRaises(ValueError):
                apply_motifs(base, motifs, material, parts='lead', unit=unit)
        for name, field in [('notes', 1), ('notes', 2), ('chords', 2), ('chords', 4)]:
            corrupt = deepcopy(material)
            corrupt[name][0][field] += 1
            with self.assertRaises(ValueError):
                apply_motifs(base, motifs, corrupt, parts='lead', unit=(1, 4))
        with self.assertRaisesRegex(ValueError, 'part range'):
            apply_motifs(base, motifs, harmonize_motifs(motifs, pitch_range=(72, 84)),
                         parts='lead', unit=(1, 4))
