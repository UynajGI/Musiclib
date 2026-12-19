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
    def test_java_entry_draw_order_and_single_attempt(self):
        source = '(rule (entry) (Seg2) 1.0)\n(rule (Seg2) (C2) 0.25)\n(rule (Seg2) (A2) 0.75)'
        args = dict(start='entry', length='2', version='sample')
        with self.assertRaisesRegex(ValueError, 'random mode'):
            Grammar.from_improvisor(source, random_mode='unknown', **args)
        default = Grammar.from_improvisor(source, **args)
        explicit = Grammar.from_improvisor(source, random_mode='python', **args)
        self.assertNotIn('java_weights', default._settings())
        self.assertEqual([attempt(default, s) for s in range(64)], [attempt(explicit, s) for s in range(64)])
        java = Grammar.from_improvisor(source, random_mode='java', **args)
        self.assertEqual(java.expand(), default.expand())
        frozen, trace = java.sample(seed=0)
        self.assertEqual(trace['random_mode'], 'java')
        self.assertEqual(trace['tree'], [['entry', 0, 0], ['Seg2', 0, 1]])
        self.assertEqual(trace['source_lines'], [1, 2])
        self.assertEqual(trace['branch_probability'], [1, 4])
        self.assertEqual(trace['events'], [['C', [2, 1]]])
        self.assertEqual(frozen.expand()[0]['events'], trace['events'])
        self.assertEqual(trace, java.sample(seed=1 << 48)[1] | {'seed': 0})
        self.assertEqual(attempt(java, 0), dict(trace, status='accepted'))
        with self.assertRaisesRegex(ValueError, "'approach_without_target': 1"):
            java.sample(seed=1)
        rejected = attempt(java, 1)
        self.assertEqual(rejected['events'], [['A', [2, 1]]])
        self.assertEqual(rejected['tree'][-1], ['Seg2', 1, 1])
        self.assertEqual(rejected['attempts'], 1)

    def test_java_draw_tables_preserve_probabilities_and_local_bodies(self):
        def load(first, second, terminal):
            text = f'(rule (line) (R2) {first})\n(rule (line) ({terminal}2) {second})'
            return Grammar.from_improvisor(text, start='line', length=2, version='table', random_mode='java')

        a, b, c = load(1, 3, 'C'), load(3, 1, 'C'), load(1, 3, 'R')
        first = attempt(a, 0)
        self.assertEqual(first['events'], [['C', [2, 1]]])
        self.assertEqual(first['branch_probability'], [3, 4])
        for grammar, branch in ((b, 0), (c, 1)):
            trace = attempt(grammar, 0)
            self.assertEqual(trace['tree'], [['line', branch, 0]])
            self.assertEqual(trace['branch_probability'], [3, 4])
            self.assertEqual(trace['events'], [['R', [2, 1]]])
        self.assertEqual(attempt(a, 0), first)

    def test_java_sampling_reuses_only_matching_context(self):
        grammar = Grammar(2, {'bar': [[1, 'x x']], 'x': [[1, 'R(1)', {'rest': True}],
                                                        [1, 'C(1)', {'rest': False}]]},
                          java_weights={'bar': [1.0], 'x': [1.0, 1.0]})
        for rest, role in [(False, 'C'), (True, 'R'), (False, 'C')]:
            _, trace = grammar.sample(seed=7, context={'rest': rest})
            self.assertEqual(trace['events'], [[role, [1, 1]], [role, [1, 1]]])
            self.assertEqual(trace['cuts'], {'context': 2})
            self.assertEqual(trace['branch_probability'], [1, 1])
        with self.assertRaisesRegex(ValueError, "'context': 2"):
            grammar.sample(seed=7)
        grammar.productions['x'][0][0] = 0
        with self.assertRaisesRegex(ValueError, 'positive production weight'):
            grammar.sample(seed=7, context={'rest': False})

    def test_comparison_reports_disagreement_and_missing_trajectories(self):
        source = '(rule (Seg2) (R4 C2) 1.0)'
        rows, process = composer_batch(source, 'Seg2', 2, 'test', [0, 1, 2, 3], 30, random_mode='java')
        self.assertEqual(process['returncode'], 0, process['stderr'])
        self.assertEqual(rows[0]['events'], [['R', [1, 1]]])
        self.assertEqual(rows[0]['cuts'], {'length': 1})
        self.assertEqual(rows[0]['tree'], [['P', 0, 0], ['Seg2', 0, 1]])
        foreign = [['R4'], ['C4'], ['C2'], dict(status='not_run')]
        summary, trials, _, _ = compare(foreign, rows, 2, True)
        self.assertEqual(summary['trajectory'], dict(matched=1, mismatched=2, unavailable=1))
        self.assertEqual(summary['feasibility'], dict(matched=2, mismatched=1, unavailable=1))
        self.assertEqual(summary['cut'], summary['feasibility'])
        self.assertIsNone(trials[-1]['trajectory_match'])
        self.assertIsNone(trials[-1]['feasibility_match'])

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
    def test_java_seeded_trajectories(self):
        with TemporaryDirectory() as folder:
            for mode, lengths in (('segment', (2, 4)), ('recursive', (3, 4, 8))):
                output = Path(folder) / mode
                cmd = [sys.executable, '-m', 'examples.composer_grammar_peer', os.environ['IMPROVISOR_GRAMMAR'],
                       str(output), '--classpath', os.environ['IMPROVISOR_CLASSPATH'], '--java',
                       os.environ['IMPROVISOR_JAVA'], '--count', '256', '--batch-timeout', '30', '--paired-seeds',
                       '--seed', '9127', '--random-mode', 'java']
                if mode == 'recursive':
                    cmd.append('--recursive')
                subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
                for beats in lengths:
                    summary = json.loads((output / f'distribution{beats}.json').read_bytes())
                    self.assertEqual(summary['random_mode'], 'java')
                    self.assertEqual(summary['total_variation'], 0)
                    for key in ('feasibility', 'cut', 'trajectory'):
                        self.assertEqual(summary[key], dict(matched=256, mismatched=0, unavailable=0))
                    rows = json.loads((output / f'musiclib{beats}.json').read_bytes())
                    self.assertTrue(all(r['attempts'] == 1 and 'events' in r for r in rows))
                    self.assertTrue(any(r['status'] == 'rejected' for r in rows))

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
