import copy
import json
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from Services.Benchmark import (Benchmark, BenchmarkError, SymbolicMarkovModel, add_composer_rule,
                                audit_candidate, composer_candidate, load_frozen_test_executor,
                                make_preferences, make_sft, make_task, markov_adapter,
                                random_domain_candidate, replay_test_audit, validate_corpus,
                                violating_candidate)
from Services.Benchmark.benchmark import digest, task_request
from Services.Composer.composer import build_score, score_without_ids
from Services.Composer.generator_plan import Plan


class BenchmarkContract(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'lead': (60, 72)})
        self.score = build_score([[60, 62, 64, 65]])
        for index, event in enumerate(self.score['voices'][0]):
            event['id'] = f'source-{index}'
        self.task = make_task('train', 'constrained_generation', self.plan, source_group='a',
                              split='train', rules=['range'], harmony=['I'], training_allowed=True)
        self.checkpoint = self.root / 'model.json'
        SymbolicMarkovModel(seed=3).fit([[60, 62, 64, 65]]).save(self.checkpoint)

    def test_wrapped_json_and_missing_ids_are_reproducible(self):
        score = score_without_ids(self.score)
        wrapped = {'score': score, 'reward': -1}
        path = self.root / 'response.json'
        path.write_text(json.dumps(wrapped), encoding='utf-8')
        direct = audit_candidate(self.task, score)
        self.assertEqual(direct.reward, 1.0)
        self.assertEqual(direct.to_dict(), audit_candidate(self.task, path).to_dict())
        self.assertEqual(direct.to_dict(), audit_candidate(self.task, wrapped).to_dict())
        self.assertNotIn('id', score['voices'][0][0])

    def test_soft_and_zero_instance_rules(self):
        plan = add_composer_rule(self.plan, 'stay', 'melodic', 'lead', allowed=[0], weight=2)
        task = make_task('soft', 'constrained_generation', plan, source_group='soft', split='train',
                         rules=['stay'], harmony=['I'], training_allowed=True)
        result = audit_candidate(task, self.score)
        self.assertEqual((result.reward, result.soft_cost, result.counterexamples), (1.0, 6.0, []))
        self.assertEqual(result.rule_results[0]['severity'], 'soft')
        self.assertEqual(result.rule_results[0]['coverage'], 3)
        single = build_score([[{'pitch': 60, 'duration': [4, 1]}]])
        no_motion = audit_candidate(task, single)
        self.assertEqual(no_motion.coverage['not_applicable'], ['stay'])
        self.assertFalse(no_motion.coverage['uncheckable'])
        self.assertIsNone(no_motion.rule_results[0]['valid'])
        self.assertEqual(no_motion.reward, 1.0)
        preferred = make_preferences(task, self.score, build_score([[60] * 4]))
        self.assertEqual(preferred['difference_rules'], ['stay'])

    def test_vertical_hard_rule_and_single_counterexample(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'upper': (60, 72), 'lower': (48, 60)})
        plan = add_composer_rule(plan, 'octaves', 'vertical', 'upper', 'lower', allowed=[12])
        task = make_task('vertical', 'constrained_generation', plan, source_group='vertical',
                         split='dev', rules=['octaves'], harmony=['I'])
        self.assertEqual(audit_candidate(task, build_score([[60, 62], [48, 50]])).reward, 1.0)
        failed = audit_candidate(task, build_score([[60, 62], [48, 51]]))
        self.assertTrue(failed.complete)
        self.assertEqual(failed.reward, 0.0)
        self.assertEqual(len(failed.counterexamples), 1)
        self.assertEqual(failed.counterexamples[0]['start'], [1, 1])
        self.assertEqual(failed.rule_results[0]['coverage'], 2)

    def test_invalid_tasks_do_not_generate_training_labels(self):
        for task in [dict(self.task, harmony=['V']), dict(self.task, input={'plan': {}}),
                     dict(self.task, rules=['unknown']), dict(self.task, task_type='continuation')]:
            with self.assertRaises(BenchmarkError):
                make_sft(task, [self.score])
            with self.assertRaises(BenchmarkError):
                make_preferences(task, self.score, {})

    def test_event_time_voice_and_window_both_endpoints(self):
        task = make_task('edit', 'local_edit', self.plan, source_group='edit', split='train',
                         input_score=self.score, locked_event_ids=['source-0'], rules=['range'],
                         writable_window={'start': 1, 'end': 4}, harmony=['I'])
        moved = copy.deepcopy(self.score)
        line = moved['voices'][0]
        line[0], line[1] = line[1], line[0]
        failures = audit_candidate(task, moved).counterexamples
        self.assertIn('locked_event_modified', {row['kind'] for row in failures})
        outside = next(row for row in failures if row['kind'] == 'outside_writable_window')
        self.assertEqual(outside['event_ids'], ['source-0', 'source-1'])
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                    parts={'first': (60, 72), 'second': (60, 72)})
        parent = build_score([[60], [60]])
        switched = make_task('switch', 'local_edit', plan, source_group='switch', split='dev',
                             input_score=parent, locked_event_ids=['input-v0-e0'], rules=['range'], harmony=['I'],
                             writable_window={'start': 0, 'end': 1})
        parent['voices'].reverse()
        self.assertEqual(audit_candidate(switched, parent).counterexamples[0]['kind'], 'locked_event_modified')

    def test_baselines_preserve_prefix_and_edit_identity(self):
        adapter = markov_adapter(self.checkpoint, {'seed': 3})
        for kind in ('continuation', 'local_edit'):
            parent = copy.deepcopy(self.score)
            if kind == 'continuation':
                del parent['voices'][0][2:]
            task = make_task(kind, kind, self.plan, source_group='x', split='train', rules=['range'],
                             input_score=parent, harmony=['I'], locked_event_ids=['source-1'],
                             writable_window={'start': 2, 'end': 4})
            request = task_request(task, {})
            for generate in (adapter.generate, random_domain_candidate, composer_candidate):
                result = generate(request)
                self.assertEqual(result, generate(request))
                self.assertEqual(audit_candidate(task, result).reward, 1.0)
                line = result['score']['voices'][0]
                self.assertEqual(line[:2], self.score['voices'][0][:2])
                if kind == 'local_edit':
                    self.assertEqual([e['id'] for e in line], [f'source-{i}' for i in range(4)])
                negative = violating_candidate(task, result)
                self.assertEqual(negative['score']['voices'][0][:2], line[:2])
                self.assertEqual([x['kind'] for x in audit_candidate(task, negative).counterexamples], ['range'])
            if kind == 'continuation':
                task['writable_window'] = None
                changed = copy.deepcopy(self.score)
                changed['voices'][0][0]['pitch'] = changed['voices'][0][1]['pitch']
                self.assertEqual(audit_candidate(task, changed).counterexamples[0]['kind'], 'prefix_modified')

    def test_run_request_and_cross_split_source_checks(self):
        train = dict(self.task, target=self.score)
        dev = dict(self.task, split='dev', source_group='b', domain='b', task_id='dev')
        other = dict(self.task, source_group='c', domain='c', task_id='other')
        benchmark = Benchmark([train, dev, other], {})
        adapter = markov_adapter(self.checkpoint, {'seed': 3})
        record = benchmark.run('train', adapter, output_dir=self.root, budget={})
        self.assertEqual(record['request'], task_request(train, {}))
        repeated = benchmark.run('train', adapter, output_dir=self.root, budget={})
        self.assertEqual(record['task_hash'], digest(train))
        self.assertNotEqual(record['run_id'], repeated['run_id'])
        for run in (record, repeated):
            path = self.root / (run['run_id'] + '.json')
            self.assertEqual(json.loads(path.read_text(encoding='utf-8'))['response_hash'], run['response_hash'])
        self.assertFalse({'target', 'rights', 'license_id', 'split'} & record['request'].keys())
        for field in ('task_type', 'rules', 'harmony', 'writable_window', 'locked_event_ids', 'input'):
            self.assertEqual(record['request'][field], train[field])
        dev['input'] = dict(dev['input'], score=build_score([[55, 61, 63, 65, 66, 55]]))
        with self.assertRaisesRegex(BenchmarkError, 'duplicates'):
            validate_corpus([train, dev, other])
        with self.assertRaisesRegex(BenchmarkError, 'source_uri'):
            make_sft(dict(train, license_id='external'), [self.score])
        with self.assertRaisesRegex(BenchmarkError, 'booleans'):
            make_sft(dict(train, rights=dict(train['rights'], training_allowed=1)), [self.score])

    def test_command_response_is_data_not_a_local_path(self):
        import sys
        from Services.Benchmark import CommandAdapter
        path = self.root / 'score.json'
        path.write_text(json.dumps(self.score), encoding='utf-8')
        adapter = CommandAdapter([sys.executable, '-c', 'import json,sys; print(json.dumps(sys.argv[1]))', str(path)],
                                 name='string', model_version='1', model_hash='string', configuration={}, timeout_seconds=10)
        run = Benchmark([self.task], {}).run('train', adapter, output_dir=self.root, budget={})
        self.assertEqual(run['response'], str(path))
        self.assertEqual(run['score']['status'], 'parse_error')
        self.assertEqual(run['score']['reward'], 0)

    def test_composer_section_target_cannot_carry_an_answer(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                    parts={'lead': (60, 72)}).share('lead', source='A', target='B', fields=['rhythm'])
        task = make_task('form', 'constrained_generation', plan, source_group='form', split='dev',
                         harmony=['I', 'I'], rules=['range'])
        self.assertEqual(audit_candidate(task, self.score).reward, 1.0)
        self.assertEqual(task_request(task, {})['input']['plan']['shares'][0]['target'], 'B')
        task['input']['plan']['shares'][0]['target'] = self.score
        with self.assertRaises(BenchmarkError):
            task_request(task, {})

    def test_concurrent_limit_and_timeout_replay(self):
        hidden = make_task('hidden', 'constrained_generation', self.plan, source_group='hidden',
                           split='test', rules=['range'], harmony=['I'])
        inputs, ledger = self.root / 'inputs.json', self.root / 'ledger.json'
        inputs.write_text(json.dumps([hidden]), encoding='utf-8')
        config = {'seed': 3, 'budgets': {'max_seconds_per_task': 0}}
        adapter = markov_adapter(self.checkpoint, config)
        frozen = {'model_hash': adapter.metadata()['model_hash'], 'configuration': config,
                  'configuration_hash': digest(config), 'test_task_hashes': {'hidden': digest(hidden)},
                  'submission_limit': 1}
        malformed = dict(hidden, rules=['unknown'])
        inputs.write_text(json.dumps([malformed]), encoding='utf-8')
        with self.assertRaisesRegex(BenchmarkError, 'invalid task'):
            load_frozen_test_executor(inputs, adapter=adapter, ledger_path=ledger, audit_root=self.root,
                                      frozen_manifest=dict(frozen, test_task_hashes={'hidden': digest(malformed)}))
        self.assertFalse(ledger.exists())
        inputs.write_text(json.dumps([hidden]), encoding='utf-8')
        executors = [load_frozen_test_executor(inputs, frozen_manifest=frozen, adapter=adapter,
                                               ledger_path=ledger, audit_root=self.root) for _ in range(2)]
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(executor.run) for executor in executors]
        self.assertEqual(sum(f.exception() is None for f in futures), 1)
        self.assertIsInstance(next(f.exception() for f in futures if f.exception()), BenchmarkError)
        self.assertEqual(len(json.loads(ledger.read_text(encoding='utf-8'))['submissions']), 1)
        audit = self.root / 'hidden-test-1.json'
        record = json.loads(audit.read_text(encoding='utf-8'))['records'][0]
        self.assertEqual(record['score']['status'], 'timeout')
        self.assertIn('score', record['response'])
        self.assertEqual(record['request'], task_request(hidden, {**config['budgets'], 'purpose': 'frozen_test'}))
        replay = replay_test_audit(audit, inputs, ledger_path=ledger)
        self.assertTrue(replay['matches'])
        self.assertEqual(replay['summary']['successes'], 0)
