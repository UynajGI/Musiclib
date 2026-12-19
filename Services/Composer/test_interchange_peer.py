from importlib.util import find_spec
import sys
import unittest

from examples import composer_interchange_peer as peer


@unittest.skipUnless(sys.platform == 'linux', 'requires Linux VmHWM')
class Interchange(unittest.TestCase):
    def test_failures_remain_in_denominator(self):
        cases = [None, dict(data='AAAA')]
        report = peer.measure('musicxml', 'read', 'musiclib', cases, 30)
        stats = peer.summary(report)
        self.assertEqual(stats['failures'], {'upstream': 1, 'exception': 1})
        self.assertEqual((stats['total'], stats['passed'], stats['timed']), (2, 0, 1))
        timeout = peer.measure('musicxml', 'read', 'musiclib', cases, 0.000001)
        self.assertEqual(peer.summary(timeout)['failures'], {'timeout': 2})
        crashed = peer.measure('musicxml', 'read', 'musiclib', [{}, None], 30)
        self.assertEqual(peer.summary(crashed)['failures'], {'process': 2})

    @unittest.skipUnless(find_spec('music21'), 'requires music21')
    def test_excerpts(self):
        report = peer.run('excerpt', 2, 30)
        self.assertEqual(report['passed'], 2)
        self.assertGreater(report['stats']['events'], 0)
        self.assertEqual(len({r['input_sha256'] for r in report['reports'].values()}), 1)
        for name, stats in report['summary'].items():
            self.assertGreater(stats['peak_kib'], 0)
            self.assertGreaterEqual(stats['p95_ns'], stats['median_ns'])
            rows = report['reports'][name]['rows']
            peer.validate(rows[0], rows[1]['output'])
            self.assertEqual(peer.summary(report['reports'][name])['failures'], {'validation': 1})

    @unittest.skipUnless(find_spec('music21') and find_spec('mido'), 'requires music21 and mido')
    def test_prebuilt(self):
        result = peer.run('midi-prebuilt', 2, 30)
        self.assertEqual(result['passed'], 2)
        self.assertEqual(result['cases'], peer.materials('midi', 2))
        self.assertEqual(result['stats']['musiclib']['end_matches'], 2)
        for report in result['reports'].values():
            for row in report['rows']:
                self.assertGreater(row['prepare_ns'], 0)
                self.assertGreater(row['elapsed_ns'], 0)
                self.assertNotIn('losses', row['output'])

    @unittest.skipUnless(find_spec('music21') and find_spec('mido'), 'requires music21 and mido')
    def test_same_wire_bytes(self):
        for task in ('musicxml', 'midi'):
            with self.subTest(task=task):
                cases = peer.materials(task, 21)
                reports, stats = peer.exchange(task, [cases[0], cases[-1]], 30)
                for name, report in reports.items():
                    self.assertEqual(peer.summary(report)['passed'], 2, name)
                    if name.startswith('write/'):
                        self.assertEqual(report['input_sha256'], reports['write/musiclib']['input_sha256'])
                        inputs = {reports[f'read/{name[6:]}/{reader}']['input_sha256'] for reader in peer.ENGINES}
                        self.assertEqual(len(inputs), 1)
                if task == 'midi':
                    self.assertEqual(stats['musiclib']['end_matches'], 2)
                    self.assertEqual(stats['music21']['end_matches'], 0)
                    self.assertEqual(stats['music21_delay']['end_matches'], 0)
                else:
                    self.assertEqual(stats['reported_rest_splits'], 1)
