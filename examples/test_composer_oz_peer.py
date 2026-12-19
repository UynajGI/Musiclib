import json
import os
import sys
import unittest

from examples import composer_oz_peer as peer


@unittest.skipUnless(sys.platform.startswith('linux') and hasattr(os, 'pidfd_open'), 'requires Linux pidfd_open')
class OzPeer(unittest.TestCase):
    def local(self, task, case, timeout=10):
        cmd = (peer.python_command(task, case), peer.ROOT, None, json.loads)
        return peer.measured(task, case, cmd, timeout)

    def test_task_specific_subprocess_imports(self):
        import subprocess
        cases = [('S5', dict(min_steps=2)),
                 ('S6', dict(lengths=[2, 3], repetitions=[2, 2], budget_ms=1000))]
        for task, case in cases:
            with self.subTest(task=task):
                cmd = peer.python_command(task, case)
                cmd[2] += '; print(json.dumps(sorted(sys.modules)))'
                lines = subprocess.check_output(cmd, cwd=peer.ROOT, text=True, timeout=10).splitlines()
                self.assertEqual(len(lines), 2)
                loaded = json.loads(lines[-1])
                self.assertEqual([m for m in loaded if m.startswith('examples.')], ['examples.composer_oz_peer'])
                for module in ('generator', 'generator_proof', 'budget_search'):
                    self.assertNotIn('Services.Composer.' + module, loaded)

    def test_first_long_and_exhaustive_modes(self):
        case = dict(melody=[[4, 60]] * 23, width=4, bars=23, search='one')
        first = self.local('S4', case)
        self.assertEqual(first['status'], 'ok', first)
        self.assertEqual(first['check']['count'], 1)
        self.assertEqual(len(first['result'][0]), 23)
        short = dict(case, melody=[[4, 60]], bars=1, search='all')
        full = self.local('S4', short)
        self.assertEqual(full['check']['count'], 3)
        self.assertRaises(ValueError, peer.verify, 'S4', dict(short, search='one'), full['result'])
        self.assertRaises(ValueError, peer.verify, 'S4', short, [['I'], ['I']])
        self.assertRaises(ValueError, peer.verify, 'S4', short, [['V']])

    def test_failure_denominator(self):
        case = dict(name='default', max_nodes=1)
        limit = self.local('S3', case)
        self.assertEqual(limit['status'], 'node_limit', limit)
        timeout = self.local('S3', case, 0.00001)
        self.assertEqual(timeout['status'], 'timeout')
        self.assertGreater(timeout['peak_rss_kib'], 0)
        pair = dict(musiclib=limit, oz=timeout)
        pair['matched'] = peer.match('S3', case, pair)
        summary = peer.summarize([pair])
        self.assertEqual(summary['attempts'], 1)
        self.assertEqual(summary['matched'], 0)
        self.assertEqual(summary['musiclib']['statuses'], {'node_limit': 1})
        self.assertEqual(summary['oz']['timeouts'], 1)
        self.assertIsNone(summary['median_musiclib_minus_oz_seconds'])
        self.assertIsNone(summary['musiclib']['median_seconds'])

    def test_reverse_is_a_valid_negative(self):
        case = dict(generation=4, reverse=True)
        local = self.local('S7', case)
        self.assertEqual(local['status'], 'ok', local)
        self.assertFalse(local['check']['feasible'])
        self.assertEqual(peer.parse_oz('S7', case, b'0\n'), local['result'])
        self.assertRaises(ValueError, peer.verify, 'S7', dict(case, reverse=False), local['result'])

    def test_two_step_variants(self):
        self.assertRaises(ValueError, peer.parse_oz, 'S5', {}, b'0 1')
        for minimum in (2, 7):
            score = peer.solve('S5', dict(min_steps=minimum))
            self.assertEqual(len(score), 10)
            values = [value for row in score for value in
                      [row['root'], row['index'], *row['pitches'], *(round(x*1e6) for x in row['hz'])]]
            result = peer.parse_oz('S5', {}, ' '.join(map(str, values)).encode())
            self.assertEqual([x['pitches'] for x in score], [x['pitches'] for x in result])

    def test_budgeted_rhythm(self):
        case = dict(lengths=[2, 3], repetitions=[2, 2], lower_bound=1, budget_ms=1000)
        local = self.local('S6', case)
        self.assertEqual(local['status'], 'ok', local)
        self.assertEqual(local['check']['best']['cost'], 1)
        self.assertTrue(local['check']['optimal'])
        self.assertRaises(ValueError, peer.parse_oz, 'S6', case, b'1 2 3')
