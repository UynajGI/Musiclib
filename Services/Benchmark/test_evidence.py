import json
import sys
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark import (Benchmark, BenchmarkError, CommandAdapter, audit_candidate, composer_candidate,
                                load_frozen_test_executor, make_preferences, make_sft, make_task,
                                random_domain_candidate, replay_test_audit)
from Services.Benchmark.audit_reference import fixtures
from Services.Benchmark.benchmark import digest
from Services.Composer.composer import build_score, score_without_ids


class EvidenceIntegration(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        _, plan, harmony, good, bad = next(fixtures())
        self.task = make_task('melody', 'constrained_generation', plan, source_group='a', split='train',
                              harmony=harmony, rules=['range'], training_allowed=True)
        self.good, self.bad = build_score(good), build_score(bad)
        self.config = {'budgets': {'max_retries': 1, 'max_seconds_per_task': 5}}

    def test_explicit_input_constraints(self):
        task = self.task
        task['input'].update(allowed_pitches=[[60]], durations=[[2, 1], [1, 1]])
        failed = audit_candidate(task, self.good)
        self.assertEqual(failed.reward, 0)
        self.assertEqual({v['kind'] for v in failed.counterexamples}, {'allowed_pitches', 'durations'})
        for generate in (composer_candidate, random_domain_candidate):
            self.assertEqual(audit_candidate(task, generate(task)).reward, 1)
        task['input'].pop('durations')
        self.assertEqual(audit_candidate(task, composer_candidate(task)).reward, 1)
        for field, value in [('durations', [[1, 1]]), ('allowed_pitches', [[73]])]:
            with self.assertRaises(BenchmarkError):
                audit_candidate(dict(task, input={**task['input'], field: value}), self.good)

    def test_prefix_and_locked_notes_are_not_new_notes(self):
        task = dict(self.task, task_type='continuation')
        task['input'].update(allowed_pitches=[[60]], score=build_score([[67]]), durations=[[2, 1]])
        result = random_domain_candidate(task)
        self.assertEqual(audit_candidate(task, result).reward, 1)
        task['input']['durations'] = [[1, 1], [2, 1]]
        self.assertEqual(audit_candidate(task, result).reward, 1)
        task.update(task_type='local_edit', writable_window={'start': 1, 'end': 3}, locked_event_ids=['input-v0-e1'])
        task['input'].update(score=build_score([[67, 64, 62]]), durations=[[1, 1]] * 3)
        self.assertEqual(audit_candidate(task, build_score([[67, 64, 60]])).reward, 1)
        self.assertEqual(audit_candidate(task, task['input']['score']).reward, 0)

    def test_exports_are_independent_of_source_mutations(self):
        score = score_without_ids(self.good)
        row = make_sft(self.task, [score])[0]
        pair = make_preferences(self.task, score, self.bad)
        score['voices'][0].clear()
        self.task['input'].clear()
        self.assertIn('plan', row['input'])
        self.assertEqual(digest(row['target']), row['evidence']['score_hash'])
        self.assertIn('id', row['target']['voices'][0][0])
        self.assertEqual(len(pair['chosen']['voices'][0]), 3)

    def command(self, code, timeout):
        return CommandAdapter([sys.executable, '-c', code], name='command', model_version='1',
                              model_hash='test', configuration=self.config, timeout_seconds=timeout)

    def executor(self, adapter):
        task = dict(self.task, split='test')
        del task['target']
        inputs = self.root / 'inputs.json'
        inputs.write_text(json.dumps([task]), encoding='utf-8')
        manifest = {'model_hash': 'test', 'configuration_hash': digest(self.config), 'configuration': self.config,
                    'test_task_hashes': {'melody': digest(task)}, 'submission_limit': 1}
        return load_frozen_test_executor(inputs, frozen_manifest=manifest, adapter=adapter,
                                         ledger_path=self.root / 'ledger.json', audit_root=self.root)

    def test_format_error_has_no_second_chance(self):
        marker = self.root / 'called'
        command = (f'from pathlib import Path; p=Path({str(marker)!r}); '
                   f'print({json.dumps(self.good)!r} if p.exists() else "malformed"); p.touch()')
        summary = self.executor(self.command(command, 5)).run()
        self.assertEqual(summary['successes'], 0)
        path = self.root / 'hidden-test-1.json'
        record = json.loads(path.read_text(encoding='utf-8'))['records'][0]
        self.assertEqual(len(record['attempts']), 1)
        self.assertEqual(record['response']['raw_stdout'].strip(), 'malformed')
        self.assertEqual(record['score']['status'], 'parse_error')
        self.assertTrue(replay_test_audit(path, self.root / 'inputs.json', ledger_path=self.root / 'ledger.json')['matches'])

    def test_frozen_command_timeout_and_incomplete_run(self):
        with self.assertRaises(BenchmarkError):
            self.executor(self.command('raise SystemExit(1)', 1)).run()
        self.assertFalse((self.root / 'ledger.json').exists())
        adapter = self.command('raise SystemExit(1)', 5)
        with self.assertRaisesRegex(BenchmarkError, 'incomplete'):
            self.executor(adapter).run()
        ledger = json.loads((self.root / 'ledger.json').read_text(encoding='utf-8'))
        self.assertEqual(ledger['submissions'][0]['state'], 'incomplete')
        result = Benchmark([self.task], {}).run('melody', adapter, output_dir=self.root, budget=self.config['budgets'])
        self.assertEqual(len(result['attempts']), 2)
        self.assertEqual(result['score']['status'], 'adapter_error')
