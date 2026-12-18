from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from examples import composer_modes as modes
from Services.Composer import Plan, current, exchange, read_project, verify_plan, write_project


class ModesWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.project = modes.run(17)

    def test_native_path_and_local_row_rewrite_after_reload(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'modes.json'
            write_project(self.project, path)
            project = read_project(path)
        modes.check_project(project)
        parent, child = project['versions']
        generator = child['spec']['generator']
        self.assertEqual(generator['plan']['edit']['windows'], [
            dict(part='series', start=[4, 1], end=[8, 1], fields=['pitch'])])
        melody, series = parent['score']['voices']
        fixed, changed = child['score']['voices']
        self.assertEqual(melody, fixed)
        self.assertEqual(series[:12] + series[24:], changed[:12] + changed[24:])
        self.assertEqual([e['id'] for e in series], [e['id'] for e in changed])
        keys = list(map(modes.pitch, series))
        prime = keys[:12]
        self.assertEqual(sorted(prime), list(range(48, 60)))
        self.assertEqual({(b - a) % 12 for a, b in zip(prime, prime[1:])}, set(range(1, 12)))
        self.assertEqual(keys[12:24], [96 - p for p in prime])
        self.assertEqual(keys[24:], prime[::-1])
        self.assertEqual(list(map(modes.pitch, changed[12:24])), keys[12:24][::-1])
        self.assertEqual([e['duration'] for e in changed], [[1, 3]] * 36)
        path = generator['evidence']['native']
        self.assertEqual([r['onset'] for r in path if r['landing']], [[0, 1], [4, 1], [8, 1]])
        self.assertEqual([r['degree'] for r in path if r['landing']], ['do'] * 3)
        self.assertEqual([r['key'] for r in path], list(map(modes.pitch, fixed)))
        self.assertTrue(all(r['degree'] in r['allowed'] for r in path[1:]))
        self.assertEqual([Fraction(*e['duration']) for e in fixed], [1, Fraction(1, 2), Fraction(1, 2), 1, 1] * 3)
        _, report = exchange(child, 'midi')
        self.assertTrue({'source', 'native_tuning'} <= set(report['losses']))

    def test_fixed_opening_and_partial_row_with_alternate_cycle(self):
        for seed in (22, 23):
            project = modes.run(seed, mode='dorian-v1', cycle=3, opening=('do', 'me'),
                                prefix=(0, 1, 3), form='R')
            melody, series = current(project)['score']['voices']
            self.assertEqual([e['source']['mode'] for e in melody], ['dorian-v1'] * 12)
            self.assertEqual(list(map(modes.pitch, melody[:2])), [60, 63])
            self.assertEqual([e['duration'] for e in melody], [[1, 2], [1, 2], [1, 1], [1, 1]] * 3)
            self.assertEqual([modes.pitch(e) for e in melody[::4]], [60] * 3)
            keys = list(map(modes.pitch, series))
            self.assertEqual(keys[:3], [48, 49, 51])
            self.assertEqual(keys[12:24], keys[:12][::-1])
            if seed == 22:
                first = keys[:12]
            else:
                self.assertNotEqual(keys[:12], first)

    def test_impossible_opening_and_repeated_pitch_class(self):
        with self.assertRaisesRegex(ValueError, 'modal opening: infeasible'):
            modes.run(17, opening=('do', 're', 'do'))
        with self.assertRaisesRegex(ValueError, 'all-interval row: exhausted'):
            modes.run(17, prefix=(0, 1, 1))

    def test_reject_changed_degree_cycle_direction_and_inversion(self):
        version = current(self.project)
        generator = version['spec']['generator']
        plan = Plan.restore(generator['plan'])
        for field in ('degree', 'cycle', 'direction', 'inversion'):
            with self.subTest(field=field):
                score = deepcopy(version['score'])
                melody, row = score['voices']
                if field == 'degree':
                    melody[1]['source']['degree'] = 'do'
                elif field == 'cycle':
                    melody[5]['source']['degree'] = 're'
                    melody[5]['pitch'] = dict(letter='D', alter=0, octave=4)
                elif field == 'direction':
                    melody[1]['pitch']['octave'] -= 1
                else:
                    row[12]['pitch']['alter'] += 1
                report = verify_plan(plan, score, generator['harmony'])
                self.assertNotEqual(report['status'], 'passed')
                if field != 'inversion':
                    self.assertIn('native', {v['kind'] for v in report['violations']})
                with self.assertRaises(ValueError):
                    modes.check_score(dict(version, score=score))
