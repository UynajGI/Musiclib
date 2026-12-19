from functools import partial
import json
import os
from pathlib import Path
import sys
import unittest

from examples.composer_search_peer import (
    SCORE_CEILING, check, isolated, melody, native, optimize_musiclib, optimize_native,
    pair, programs, ranked, seeded, summary,
)


class SearchPeer(unittest.TestCase):
    def test_continuation_preserves_first_witness_and_budget(self):
        for case, ceiling in SCORE_CEILING.items():
            with self.subTest(case=case):
                first = melody(case, 32, True)
                for budget in (0, first['nodes']-1):
                    short = optimize_musiclib(case, budget)
                    self.assertEqual(short['status'], 'max_nodes')
                    self.assertEqual(short['nodes'], budget)
                    self.assertIsNone(short['first'])
                    self.assertIsNone(short['best'])
                result = optimize_musiclib(case, 32)
                self.assertEqual(result['first']['witness'], first['witness'])
                self.assertEqual(result['first']['node'], first['nodes'])
                self.assertEqual(result['nodes'], 32)
                self.assertEqual(result['stop'], 'max_nodes')
                self.assertGreater(result['solutions'], 1)
                for step in result['improvements']:
                    self.assertEqual(step['cost'], ceiling-check(case, step['witness']))
                self.assertLessEqual(result['best']['cost'], result['first']['cost'])

    def test_continuous_search_improves_periodic_scale(self):
        result = optimize_musiclib(2, 4096)
        self.assertEqual(result['first']['cost'], 52)
        self.assertLess(result['best']['cost'], result['first']['cost'])
        self.assertEqual(result['best'], result['improvements'][-1])
        for previous, step in zip(result['improvements'], result['improvements'][1:]):
            self.assertLess(previous['node'], step['node'])
            self.assertGreater(previous['cost'], step['cost'])
            self.assertEqual(optimize_musiclib(2, step['node']-1)['best'], previous)
            self.assertEqual(optimize_musiclib(2, step['node'])['best'], step)

    def test_seeded_search_replays_first_and_improvements_within_budget(self):
        for case, ceiling in SCORE_CEILING.items():
            with self.subTest(case=case):
                first = melody(case, 32, True, seed=7)
                result = optimize_musiclib(case, 4096, seed=7)
                self.assertEqual((result['seed'], result['nodes'], result['stop']), (7, 4096, 'max_nodes'))
                self.assertEqual(result['first']['witness'], first['witness'])
                self.assertEqual(result['first']['node'], first['nodes'])
                short = optimize_musiclib(case, first['nodes']-1, seed=7)
                self.assertEqual(short['status'], 'max_nodes')
                self.assertIsNone(short['first'])
                for step in result['improvements']:
                    self.assertEqual(step['cost'], ceiling-check(case, step['witness']))
                    self.assertEqual(optimize_musiclib(case, step['node'], seed=7)['best'], step)
                repeated = optimize_musiclib(case, 4096, seed=7)
                for key in ('first', 'best', 'improvements', 'solutions', 'nodes'):
                    self.assertEqual(result[key], repeated[key])

    def test_independent_seeds_diversify_equal_cost_choices(self):
        for case in (1, 2, 4, 5):
            with self.subTest(case=case):
                runs = [optimize_musiclib(case, 4096, seed=s) for s in range(1, 11)]
                default = optimize_musiclib(case, 4096)
                self.assertNotIn('seed', default)
                self.assertEqual({r['best']['cost'] for r in runs}, {default['best']['cost']})
                self.assertEqual(len({tuple(r['best']['witness']) for r in runs}), 10)
        for seed in (True, 0, -1, 1.5, '7'):
            with self.subTest(seed=seed), self.assertRaises(ValueError):
                optimize_musiclib(1, 32, seed=seed)

    def test_invalid_traces(self):
        witness = melody(1, 32, True)['witness']
        for trace in ([(33, witness)], [(8, witness), (10, witness)],
                      [(8, witness), (7, witness[::-1])], [(9, [36, 84, 84, 84, 84, 84, 84])]):
            with self.assertRaises(ValueError):
                ranked(1, 32, 32, False, trace)
        with self.assertRaises(ValueError):
            ranked(1, 32, 31, False, [])
        with self.assertRaises(ValueError):
            seeded('{GUtils.setRandomGeneratorSeed 0}', 0)

    @unittest.skipUnless(sys.platform.startswith('linux'), 'requires Linux RSS reporting')
    def test_invalid_runs_remain_in_denominator(self):
        invalid = isolated(partial(ranked, 2, 32, 32, False, [(13, [60]*12)]))
        self.assertEqual(invalid['status'], 'invalid')
        self.assertGreater(invalid['peak_rss_kib'], 0)
        self.assertGreater(invalid['wall_seconds'], 0)
        result = summary([dict(musiclib=invalid, strasheela=invalid, cost_delta=dict(first=None, best=None))])
        self.assertEqual(result['attempts'], 1)
        self.assertEqual(result['best']['paired'], 0)
        self.assertIsNone(result['musiclib']['p95_seconds'])

    @unittest.skipUnless(os.getenv('S8_REPORT'), 'requires a default S8 comparison run')
    def test_default_report(self):
        report = json.loads(Path(os.environ['S8_REPORT']).read_text(encoding='utf-8'))
        baselines = {b['case']: b for b in report['cases'] if b['case']}
        runs = report['optimization']
        self.assertEqual(len(report['cases']), 11)
        self.assertEqual(len(runs), 50)
        self.assertEqual({(p['case'], p['seed']) for p in runs},
                         {(c, s) for c in SCORE_CEILING for s in range(1, 11)})
        self.assertEqual(report['summary'], summary(runs))
        for trial in runs:
            case = trial['case']
            for name in ('musiclib', 'strasheela'):
                result = trial[name]
                self.assertEqual(result['status'], 'feasible', result)
                self.assertEqual(result['nodes'], 4096)
                self.assertLessEqual(result['best']['cost'], result['first']['cost'])
                self.assertEqual(result['best']['cost'], SCORE_CEILING[case]-check(case, result['best']['witness']))
                if trial['seed'] == baselines[case]['seed']:
                    self.assertEqual(result['first']['witness'], baselines[case][name]['witness'])
            self.assertGreater(trial['musiclib']['oz_replay_seconds'], 0)

    @unittest.skipUnless(os.getenv('S8_SOURCE'), 'requires Mozart and Strasheela')
    def test_native_continuation_and_replay(self):
        paths = tuple(Path(os.environ['S8_'+name]) for name in ('BUILD', 'ENGINE', 'MODULES'))
        program = list(programs(Path(os.environ['S8_SOURCE'])))[2]
        source = seeded(program, 1)
        first = native(source, paths, 0, 32)
        self.assertEqual(first['status'], 'feasible', first)
        short = optimize_native(2, source, paths, first['nodes']-1)
        self.assertEqual(short['status'], 'max_nodes')
        self.assertIsNone(short['best'])
        trial = pair(2, program, paths, 32, 1)
        for name in ('musiclib', 'strasheela'):
            self.assertEqual(trial[name]['status'], 'feasible', trial[name])
        self.assertEqual(trial['strasheela']['first']['witness'], first['witness'])
        self.assertEqual(trial['strasheela']['first']['node'], first['nodes'])
        self.assertGreater(trial['musiclib']['oz_replay_seconds'], 0)
        for name in ('musiclib', 'strasheela'):
            self.assertEqual(trial[name]['nodes'], 32)
            self.assertGreater(trial[name]['solutions'], 1)
            self.assertGreater(trial[name]['peak_rss_kib'], 0)
        self.assertEqual(trial['cost_delta']['best'],
                         trial['musiclib']['best']['cost']-trial['strasheela']['best']['cost'])
        seeded_trial = pair(2, program, paths, 32, 1, seed_musiclib=True)
        for name in ('musiclib', 'strasheela'):
            self.assertEqual(seeded_trial[name]['status'], 'feasible', seeded_trial[name])
        self.assertEqual(seeded_trial['musiclib']['seed'], 1)
        self.assertEqual(seeded_trial['musiclib']['first']['witness'], melody(2, 32, True, seed=1)['witness'])
        self.assertEqual(seeded_trial['strasheela']['first'], trial['strasheela']['first'])
        self.assertGreater(seeded_trial['musiclib']['oz_replay_seconds'], 0)


if __name__ == '__main__':
    unittest.main()
