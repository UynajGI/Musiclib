from copy import deepcopy
import unittest

from Services.Composer.lsystem import Motif, harmonize_motifs, parallel_rewrite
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
