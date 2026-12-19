import unittest
from importlib.util import find_spec

from Services.Composer import enharmonic
from examples.composer_spelling_peer import compare, expected, inputs, musiclib_renderer, run


class Spelling(unittest.TestCase):
    def test_adjacent_letter(self):
        for (a, x, i), (b, y, j) in [(('C', 1, 4), ('D', -1, 4)), (('B', 1, 3), ('C', 0, 4)),
                                      (('B', 0, 3), ('C', -1, 4)), (('F', 2, 4), ('G', 0, 4))]:
            left = dict(letter=a, alter=x, octave=i)
            right = dict(letter=b, alter=y, octave=j)
            self.assertEqual(enharmonic(left, direction=1), right)
            self.assertEqual(enharmonic(right, direction=-1), left)

    def test_invalid_pitch_or_direction(self):
        for letter, alter, octave, direction in [('H', 0, 3, 1), ('A', 0.5, 4, 1), ('B', 0, 9, 1),
                                                  ('C', 0, 0, -1), ('B', 0, 4, True), ('D', 1, 3, 0)]:
            with self.assertRaises(ValueError):
                enharmonic(dict(letter=letter, alter=alter, octave=octave), direction=direction)

    def test_musicxml(self):
        render = musiclib_renderer()
        for seed in range(700, 705):
            case = inputs(seed)
            with self.subTest(instrument=case['instrument']):
                self.assertEqual(render(case), expected(case))

    @unittest.skipUnless(find_spec('resource'), 'requires process memory statistics')
    def test_symbolic_spelling_and_xml_roundtrip(self):
        report = run('musiclib', 700, 5)
        self.assertEqual(report['timing'], 'symbolic_spelling')
        for row in report['rows']:
            self.assertTrue(row['passed'], row.get('error'))
            self.assertEqual(row['xml_output'], row['output'])
            self.assertGreater(row['xml_ns'], 0)
            self.assertGreater(row['elapsed_ns'], 0)

    @unittest.skipUnless(find_spec('music21'), 'requires music21')
    def test_peer_and_corruption(self):
        reports = [run(engine, 700, 5) for engine in ('musiclib', 'music21')]
        self.assertTrue(all(row['passed'] for row in compare(reports, 700, 5)['pairs']))
        for report in reports:
            output = report['rows'][1]['output']
            for field in ('written', 'sounding'):
                line = output[field]
                original = line[0]
                for invalid in (line[1], [*original[:2], original[2] + 1]):
                    line[0] = invalid
                    with self.assertRaises(ValueError):
                        compare(reports, 700, 5)
                line[0] = original
            output['to_sounding'] = 2
            with self.assertRaises(ValueError):
                compare(reports, 700, 5)
            output['to_sounding'] = -2
