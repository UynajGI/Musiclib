from copy import deepcopy
from importlib.util import find_spec
import unittest

from examples.composer_tuning_peer import compare, errors, inputs, musiclib_renderer, run


class TuningPeer(unittest.TestCase):
    def test_native_measurements(self):
        case = inputs(700)
        line = musiclib_renderer()(case)
        self.assertEqual(len(line), 16)
        self.assertLess(errors('musiclib', case, line)['audio_cents'], 1)
        tuned = {tuple(event['pitch']): event for event in line}
        self.assertEqual(tuned['C', 0, 4]['hz'], tuned['B', 1, 3]['hz'])
        self.assertTrue(any(event['cents'] > 1 for event in line))
        self.assertTrue(any(event['cents'] < -1 for event in line))
        for hz in (float('nan'), line[0]['hz'] * 1.01):
            line[0]['measured_hz'] = hz
            with self.assertRaises(ValueError):
                errors('musiclib', case, line)

    @unittest.skipUnless(find_spec('resource'), 'requires process memory statistics')
    def test_symbolic_tuning_and_audio_measurement(self):
        report = run('musiclib', 700, 2)
        self.assertEqual(report['timing'], 'symbolic_tuning')
        for row in report['rows']:
            self.assertTrue(row['passed'], row.get('error'))
            self.assertLess(row['max_errors']['audio_cents'], 1)
            self.assertGreater(row['elapsed_ns'], 0)
            self.assertGreater(row['audio_ns'], 0)

    @unittest.skipUnless(find_spec('music21'), 'requires music21')
    def test_reject_changed_witness(self):
        reports = [run(engine, 700, 2) for engine in ('musiclib', 'music21')]
        self.assertTrue(all(pair['passed'] for pair in compare(reports, 700, 2)['pairs']))
        for engine in range(2):
            for key, value in [('pitch', ['B', 1, 3]), ('hz', 440), ('cents', float('nan')), ('cents', 20)]:
                changed = deepcopy(reports)
                line = changed[engine]['rows'][0]['output']
                event = next(item for item in line if item['pitch'] == ['C', 0, 4])
                event[key] = value
                with self.assertRaises(ValueError):
                    compare(changed, 700, 2)
            changed = deepcopy(reports)
            changed[engine]['rows'][0]['case']['ratios'][0] = [9, 8]
            with self.assertRaises(ValueError):
                compare(changed, 700, 2)
