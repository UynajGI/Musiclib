import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples.composer_grammar_peer import attempt, compare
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

    def test_malformed_input_fails(self):
        with self.assertRaisesRegex(ValueError, 'unknown grammar token'):
            attempt(Grammar.bar(2, [[1, 'unknown']]), 0)
        with self.assertRaises(ValueError):
            compare([['C2']], [], 2, True)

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
