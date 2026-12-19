import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples.composer_grammar_peer import attempt, compare, composer_batch, native
from Services.Composer import Grammar


class GrammarPeerTest(unittest.TestCase):
    def test_one_attempt_and_paired_resampling(self):
        grammar = Grammar.bar(2, [[1, 'A(1) R(1)'], [1, 'C(2)']])
        records = [attempt(grammar, seed) for seed in range(32)]
        self.assertTrue(all(r['attempts'] == 1 for r in records))
        failed = [r for r in records if 'error' in r]
        self.assertTrue(0 < len(failed) < len(records))
        for r in failed:
            self.assertEqual(r['cuts'], {'approach_without_target': 1})
        foreign = [['A4', 'R4'] if 'error' in r else ['C2'] for r in records]
        summary, trials, left, right = compare(foreign, records, 2, True)
        self.assertEqual(left, right)
        self.assertEqual(summary['musiclib_rejection_rate'], len(failed) / len(records))
        self.assertEqual(summary['native_rejected'], len(failed))
        self.assertEqual(summary['rejection_difference']['ci95'], [0, 0])
        self.assertTrue(all(t['native_seed'] == t['musiclib_seed'] == t['index'] for t in trials))
        separate, trials, _, _ = compare(foreign, records, 2, False)
        self.assertTrue(all(t['native_seed'] is None for t in trials))
        self.assertEqual(separate['rejection_difference']['bootstrap'], 'independent')
        self.assertGreater(separate['rejection_difference']['ci95'][1], 0)

    def test_empty_conditional_distribution_retains_rejections(self):
        grammar = Grammar.bar(2, [[1, 'C(3)']])
        records = [attempt(grammar, seed) for seed in range(4)]
        summary, trials, left, right = compare([['C4'], ['C2'], ['C2'], ['C2']], records, 2, True)
        self.assertEqual((sum(left.values()), right), (3, {}))
        self.assertIsNone(summary['total_variation'])
        self.assertEqual(summary['musiclib_cuts'], {'length_or_events': 4})
        self.assertEqual(trials[0]['native_cut'], 'length')
        self.assertEqual(summary['rejection_difference']['musiclib_minus_native'], 0.75)

    def test_composer_batch_keeps_full_denominator(self):
        text = '(rule (Seg2) (C2) 1.0)'
        seeds = [53, 19, 7]
        grammar = Grammar.from_improvisor(text, start='Seg2', length=2, version='test', depth=16)
        rows, process = composer_batch(text, 'Seg2', 2, 'test', seeds, 30)
        self.assertEqual(process['returncode'], 0, process['stderr'])
        self.assertEqual(rows, [attempt(grammar, seed) for seed in seeds])
        self.assertGreater(process['seconds'], 0)
        for source, limit, status in [(text, 1e-9, 'timeout'), ('', 30, 'failed')]:
            rows, process = composer_batch(source, 'Seg2', 2, 'test', seeds, limit)
            self.assertEqual([r['seed'] for r in rows], seeds)
            self.assertEqual([r['status'] for r in rows], [status, 'not_run', 'not_run'])
            self.assertEqual(process['timed_out'], status == 'timeout')
            summary, _, _, _ = compare([['C2']] * 3, rows, 2, True)
            self.assertEqual(summary['musiclib_unsuccessful_rate'], 1)
            self.assertEqual(summary['musiclib_rejected'], 0)

    def test_malformed_input_fails(self):
        record = attempt(Grammar.bar(2, [[1, 'unknown']]), 0)
        self.assertEqual(record['status'], 'failed')
        self.assertIn('unknown grammar token', record['error'])
        summary, _, _, _ = compare([['C2']], [record], 2, True)
        self.assertEqual(summary['musiclib_outcomes'], {'failed': 1})
        self.assertEqual(summary['musiclib_rejected'], 0)
        self.assertEqual(summary['musiclib_unsuccessful_rate'], 1)
        with self.assertRaises(ValueError):
            compare([['C2']], [], 2, True)

    @unittest.skipUnless(all(os.environ.get(key) for key in ('IMPROVISOR_GRAMMAR', 'IMPROVISOR_CLASSPATH',
                                                             'IMPROVISOR_JAVA')), 'requires Impro-Visor and OpenJDK')
    def test_native_timeout_and_process_failure(self):
        source = Path(os.environ['IMPROVISOR_GRAMMAR']).read_text()
        for classpath, timeout, status in ((os.environ['IMPROVISOR_CLASSPATH'], 1e-9, 'timeout'),
                                           ('/missing/improvisor/classes', 180, 'failed')):
            rows, process = native(os.environ['IMPROVISOR_JAVA'], classpath, source, 2, 3, False, None, timeout)
            self.assertEqual([r['status'] for r in rows], [status, 'not_run', 'not_run'])
            self.assertEqual(process['timed_out'], status == 'timeout')
            if status == 'failed':
                self.assertNotEqual(process['returncode'], 0)
                self.assertTrue(process['stderr'])
            records = [attempt(Grammar.bar(2, [[1, 'C(2)']]), seed) for seed in range(3)]
            summary, _, _, _ = compare(rows, records, 2, False)
            self.assertEqual(summary['native_outcomes'], {status: 1, 'not_run': 2})
            self.assertEqual(summary['native_rejected'], 0)
            self.assertEqual(summary['native_unsuccessful_rate'], 1)

    @unittest.skipUnless(all(os.environ.get(key) for key in ('IMPROVISOR_GRAMMAR', 'IMPROVISOR_CLASSPATH',
                                                             'IMPROVISOR_JAVA')), 'requires Impro-Visor and OpenJDK')
    def test_native_seed_replay(self):
        with TemporaryDirectory() as folder:
            outputs = [Path(folder) / name for name in ('first', 'second')]
            for output in outputs:
                subprocess.run([sys.executable, '-m', 'examples.composer_grammar_peer', os.environ['IMPROVISOR_GRAMMAR'],
                                str(output), '--classpath', os.environ['IMPROVISOR_CLASSPATH'],
                                '--java', os.environ['IMPROVISOR_JAVA'], '--count', '128', '--paired-seeds',
                                '--seed', '91', '--recursive'], check=True, stdout=subprocess.DEVNULL)
            for beats in (3, 4, 8):
                for name in ('native', 'musiclib', 'trials', 'distribution'):
                    first, second = [(output / f'{name}{beats}.json').read_bytes() for output in outputs]
                    self.assertEqual(first, second)
                summary = json.loads((outputs[0] / f'distribution{beats}.json').read_bytes())
                for engine in ('native', 'musiclib'):
                    self.assertEqual(summary[engine + '_samples'], 128)
                    self.assertEqual(sum(summary[engine].values()) + summary[engine + '_rejected'], 128)


if __name__ == '__main__':
    unittest.main()
