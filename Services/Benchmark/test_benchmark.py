"""Real integration checks for the Benchmark SDK; no mocked Composer or IO."""

import copy
import json
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.benchmark import (Benchmark, BenchmarkError, CallableAdapter, SymbolicMarkovModel,
                       audit_candidate, batch_reward, digest, evaluate_pair, load_frozen_test_executor,
                       make_preferences, make_sft, make_task, replay_test_audit,
                       score_distribution, training_manifest, validate_corpus)
from Services.Composer.generator_plan import Plan
from Services.Composer.composer import build_score


class BenchmarkIntegration(unittest.TestCase):
    def setUp(self):
        self.plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                         parts={'lead': (60, 72), 'bass': (48, 60)}).progression([(2, 'I')])
        self.score = build_score([[64, 67], [48, 48]])
        self.task = make_task('train-1', 'constrained_generation', self.plan,
                              source_group='generated-a', split='train', rules=['range'],
                              harmony=['I'], training_allowed=True)

    def test_melodic_range_positive_negative_boundary_and_missing_input(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'melody': (60, 72)})
        task = make_task('melody-range', 'constrained_generation', plan,
                         source_group='range-family', split='train', rules=['range'], harmony=['I'],
                         training_allowed=True)
        boundary = build_score([[{'pitch': 60, 'duration': [1, 2]},
                                 {'pitch': 72, 'duration': [1, 2]}]])
        self.assertEqual(audit_candidate(task, boundary).reward, 1.0)
        outside = build_score([[{'pitch': 59, 'duration': [1, 1]}]])
        self.assertEqual(audit_candidate(task, outside).reward, 0.0)
        self.assertIn('range', {item.get('kind') for item in audit_candidate(task, outside).counterexamples})
        missing = {'version': 1, 'voices': [[{'duration': [1, 1]}]]}
        self.assertFalse(audit_candidate(task, missing).parseable)

    def test_real_composer_audit_and_ignores_self_score(self):
        positive = audit_candidate(self.task, {'score': self.score, 'model_score': 1e9})
        self.assertTrue(positive.parseable)
        self.assertEqual(positive.reward, 1.0)
        bad = copy.deepcopy(self.score)
        bad['voices'][0][0]['pitch'] = {'letter': 'C', 'alter': 0, 'octave': 8}
        result = audit_candidate(self.task, {'score': bad, 'self_rating': 'pass'})
        self.assertEqual(result.reward, 0.0)

    def test_empty_and_missing_fields_fail_separately(self):
        self.assertFalse(audit_candidate(self.task, {'version': 1, 'voices': []}).parseable)
        incompatible = {'version': 1, 'voices': [[{'pitch': None, 'duration': [1, 1]}]]}
        result = audit_candidate(self.task, incompatible)
        self.assertTrue(result.parseable)
        self.assertEqual(result.status, 'task_mismatch')
        self.assertEqual(result.reward, 0.0)

    def test_external_musicxml_is_reparsed_for_scoring(self):
        from Services.Benchmark.benchmark import ROOT
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'upper': (0, 127), 'lower': (0, 127)})
        task = make_task('external-xml', 'constrained_generation', plan,
                         source_group='fixture-example', split='dev', rules=['range'], harmony=['I'])
        xml_path = ROOT / 'Services' / 'IO' / 'fixtures' / 'duet-two-parts.musicxml'
        result = audit_candidate(task, xml_path, input_format='musicxml')
        self.assertTrue(result.parseable)
        self.assertEqual(result.projection['lost_fields'], [])

    def test_midi_projection_preserves_tracks_and_marks_spelling_loss(self):
        from Services.Benchmark.benchmark import score_io
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'candidate.mid'
            path.write_bytes(score_io.FORMATS['midi'].write(self.score))
            result = audit_candidate(self.task, path, input_format='midi')
        self.assertEqual([item['track'] for item in result.projection['track_map']], [0, 1])
        self.assertIn('pitch_spelling', result.projection['lost_fields'])

    def test_acceptance_cli_rejects_mixed_test_tasks_as_a_whole(self):
        from Services.Benchmark.cli import main
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tasks = [copy.deepcopy(self.task), dict(self.task, task_id='hidden', split='test')]
            for name, value in (('tasks.json', tasks), ('profile.json', {}), ('candidates.json', [])):
                (root / name).write_text(json.dumps(value), encoding='utf-8')
            with self.assertRaises(SystemExit) as raised:
                main(['acceptance', '--tasks', str(root / 'tasks.json'), '--profile', str(root / 'profile.json'),
                      '--candidates', str(root / 'candidates.json'), '--out', str(root / 'report.json')])
            self.assertEqual(raised.exception.code, 2)
            self.assertFalse((root / 'report.json').exists())

    def test_random_baseline_is_valid_scoredata_and_io_schema(self):
        from Services.Benchmark import random_domain_candidate
        from Services.IO import score_io
        candidate = random_domain_candidate(self.task, seed=11)
        self.assertEqual(candidate['score']['version'], 1)
        self.assertTrue(all(set(event) == {'id', 'pitch', 'duration'}
                            for voice in candidate['score']['voices'] for event in voice))
        from Services.Composer.composer import score_without_ids
        ids = [[event['id'] for event in voice] for voice in candidate['score']['voices']]
        projected = score_without_ids(candidate['score'])
        normalized = score_io.lean_score('normalize', json.dumps(projected).encode('utf-8'))
        self.assertEqual(ids, [[event['id'] for event in voice] for voice in candidate['score']['voices']])
        self.assertEqual(len(normalized['voices']), len(candidate['score']['voices']))
        self.assertEqual([[event['duration'] for event in voice] for voice in normalized['voices']],
                         [[event['duration'] for event in voice] for voice in candidate['score']['voices']])
        self.assertEqual([[event['pitch'] for event in voice] for voice in normalized['voices']],
                         [[event['pitch'] for event in voice] for voice in candidate['score']['voices']])

    def test_satb_v7_to_i_composer_reference(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('close', 1)],
                    parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}).progression(
                        [(1, 'V7'), (1, 'I')], cadence='perfectAuthentic', chorale=True)
        score = build_score([[71, 72], [65, 64], [62, 60], [43, 48]])
        task = make_task('satb', 'constrained_generation', plan, source_group='satb', split='dev',
                         rules=['chorale', 'resolution', 'cadence', 'spelling'], harmony=['V7', 'I'])
        report = audit_candidate(task, score)
        self.assertEqual(report.status, 'passed')
        self.assertTrue(all(r['valid'] and r['coverage'] for r in report.rule_results))
        changed = copy.deepcopy(score)
        changed['voices'][1][1]['pitch'] = {'letter': 'G', 'alter': 0, 'octave': 4}
        bad = audit_candidate(task, changed)
        self.assertEqual(bad.status, 'failed')
        self.assertFalse(bad.rule_results[0]['valid'])
        self.assertFalse(bad.rule_results[1]['valid'])

    def test_silence_truncation_and_writable_window_fail(self):
        silent = build_score([[None, None], [None, None]])
        self.assertEqual(audit_candidate(self.task, silent).reward, 0.0)
        truncated = build_score([[64], [48]])
        short_result = audit_candidate(self.task, truncated)
        self.assertEqual(short_result.reward, 0.0)
        self.assertIn('form_length', {item.get('kind') for item in short_result.counterexamples})
        self.task['task_type'] = 'local_edit'
        self.task['input']['score'] = copy.deepcopy(self.score)
        self.task['writable_window'] = {'start': 1, 'end': 2}
        outside = copy.deepcopy(self.score)
        outside['voices'][0][0]['pitch'] = {'letter': 'D', 'alter': 0, 'octave': 4}
        self.assertIn('outside_writable_window', {item.get('kind') for item in audit_candidate(self.task, outside).counterexamples})

    def test_changed_locked_event_rejected(self):
        parent = copy.deepcopy(self.score)
        self.task['task_type'] = 'local_edit'
        self.task['input']['score'] = parent
        self.task['writable_window'] = {'start': 0, 'end': 2}
        self.task['locked_event_ids'] = [parent['voices'][0][0]['id']]
        changed = copy.deepcopy(parent)
        changed['voices'][0][0]['pitch'] = {'letter': 'D', 'alter': 0, 'octave': 4}
        result = audit_candidate(self.task, changed)
        self.assertEqual(result.reward, 0.0)
        self.assertIn('locked_event_modified', {x['kind'] for x in result.counterexamples})

    def test_train_only_exports_and_split_leakage_rejected(self):
        self.assertEqual(len(make_sft(self.task, [{'score': self.score}])), 1)
        self.assertIsNone(make_preferences(self.task, {'score': self.score}, {'score': self.score}))
        self.assertIsNone(make_preferences(self.task, self.score, {'version': 1, 'voices': []}))
        unlicensed = copy.deepcopy(self.task)
        unlicensed['rights']['training_allowed'] = False
        with self.assertRaises(BenchmarkError):
            make_sft(unlicensed, [{'score': self.score}])
        unlicensed = copy.deepcopy(self.task)
        unlicensed['split'] = 'dev'
        with self.assertRaises(BenchmarkError):
            make_sft(unlicensed, [{'score': self.score}])
        unlicensed = copy.deepcopy(self.task)
        unlicensed['split'] = 'test'
        with self.assertRaises(BenchmarkError):
            make_sft(unlicensed, [{'score': self.score}])
        tasks = [dict(self.task, task_id=f'x-{i}', domain=f'd{i}', split=split)
                 for i, split in enumerate(('train', 'dev', 'test'))]
        tasks[1]['source_group'] = tasks[0]['source_group']
        with self.assertRaises(BenchmarkError):
            validate_corpus(tasks)

    def test_training_manifest_and_test_score_isolation(self):
        tasks = [copy.deepcopy(self.task),
                 dict(self.task, task_id='dev-task', split='dev', domain='modal_traditional',
                      source_group='modal-group'),
                 dict(self.task, task_id='test-task', split='test', domain='rhythmic_traditional',
                      source_group='rhythm-group')]
        manifest = training_manifest(tasks)
        self.assertEqual(manifest['task_ids'], ['train-1'])
        self.assertNotIn('test-task', json.dumps(manifest))
        with self.assertRaises(BenchmarkError):
            Benchmark(tasks, {'profile_id': 'integration'})
        with self.assertRaises(BenchmarkError):
            audit_candidate(tasks[2], self.score)
        third = dict(tasks[2], task_id='train-2', split='train')
        corpus = Benchmark([*tasks[:2], third], {'profile_id': 'integration'})
        self.assertEqual(corpus.score('dev-task', self.score).reward, 1.0)
        with self.assertRaises(BenchmarkError):
            corpus.score('test-task', self.score)
        for task in tasks[1:]:
            with self.assertRaises(BenchmarkError):
                batch_reward(corpus, [{'task_id': task['task_id'], 'output': self.score}])
            with self.assertRaises(BenchmarkError):
                make_preferences(task, self.score, self.score)
            with self.assertRaises(BenchmarkError):
                make_sft(task, [self.score])
        with self.assertRaises(BenchmarkError):
            Benchmark([tasks[0], dict(tasks[1], target=self.score), third], {})
        config = {'budgets': {'format': 'json'}}
        with tempfile.TemporaryDirectory() as tmp:
            test_inputs = Path(tmp) / 'test-inputs.json'
            for key in ('target', 'reference_solution', 'standardAnswer', 'gold'):
                hidden = copy.deepcopy(tasks[2])
                hidden.pop('target', None)
                if key == 'target':
                    hidden[key] = self.score
                else:
                    hidden['input']['nested'] = [{key: self.score}]
                test_inputs.write_text(json.dumps([hidden]), encoding='utf-8')
                with self.assertRaisesRegex(BenchmarkError, 'target-free'):
                    load_frozen_test_executor(test_inputs, adapter=None, frozen_manifest={
                        'model_hash': 'model', 'configuration': config, 'configuration_hash': digest(config),
                        'test_task_hashes': {'test-task': digest(hidden)}, 'submission_limit': 1},
                        ledger_path=Path(tmp) / 'ledger.json', audit_root=Path(tmp) / 'audit')

    def test_frozen_test_api_hides_tasks_and_replays_audit_path(self):
        test_task = make_task('test-1', 'constrained_generation', self.plan,
                              source_group='hidden-group', split='test', rules=['range'],
                              harmony=['I'], training_allowed=False)
        self.assertNotIn('target', test_task)
        config = {'temperature': 0, 'budgets': {'format': 'json'}}
        model_hash = 'weights-sha256'
        adapter = CallableAdapter(lambda request: {'score': self.score}, name='integration-model',
                                  model_version='1', model_hash=model_hash, configuration=config)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            inputs = root / 'test-inputs.json'
            inputs.write_text(json.dumps([test_task]), encoding='utf-8')
            frozen = {'model_hash': model_hash, 'configuration_hash': digest(config), 'configuration': config,
                      'test_task_hashes': {'test-1': digest(test_task)}, 'submission_limit': 1}
            ledger_path = root / 'ledger.json'
            executor = load_frozen_test_executor(inputs, adapter=adapter, frozen_manifest=frozen,
                                                 ledger_path=ledger_path, audit_root=root / 'audit')
            with self.assertRaises(TypeError):
                executor.run(adapter, budget={'format': 'json'})
            inputs.write_text(json.dumps([dict(test_task, seed=11)]), encoding='utf-8')
            with self.assertRaisesRegex(BenchmarkError, 'hashes'):
                executor.run()
            inputs.write_text(json.dumps([test_task]), encoding='utf-8')
            summary = executor.run()
            self.assertEqual(summary, {'submission': 1, 'n': 1, 'successes': 1, 'success_rate': 1.0})
            with self.assertRaisesRegex(BenchmarkError, 'limit'):
                executor.run()
            for name in ('benchmark', 'tasks', '_tasks', 'score', 'adapter', 'audit_file', 'by_id'):
                self.assertFalse(hasattr(executor, name))
            ledger = json.loads(ledger_path.read_text(encoding='utf-8'))
            audit = Path(ledger['submissions'][0]['audit_file'])
            self.assertEqual(audit.parent.resolve(), (root / 'audit').resolve())
            replay = replay_test_audit(audit, inputs, ledger_path=ledger_path)
            self.assertTrue(replay['matches'])
            self.assertEqual(replay['summary'], summary)
            self.assertEqual(ledger['submissions'][0]['audit_sha256'], replay['audit_sha256'])
            altered = json.loads(audit.read_text(encoding='utf-8'))
            altered['records'][0]['score']['reward'] = 0.0
            audit.write_text(json.dumps(altered), encoding='utf-8')
            with self.assertRaisesRegex(BenchmarkError, 'ledger'):
                replay_test_audit(audit, inputs, ledger_path=ledger_path)

    def test_muspy_mgeval_and_train_only_frechet_crosscheck(self):
        sequences = [[60, 64], [60, 64]]
        reference = [[60, 67], [60, 67]]
        training = [[60, 62], [64, 67], [67, 65]]
        report = score_distribution(sequences, reference, training)
        self.assertEqual(report['muspy_pitch_range_mean_gap'], 3.0)
        self.assertEqual(report['mgeval_pitch_range_mean_gap'], 3.0)
        self.assertEqual(report['muspy_n_pitches_used_mean_gap'], 0.0)
        self.assertEqual(report['mgeval_total_used_pitch_mean_gap'], 0.0)
        self.assertEqual(report['embedding']['fit_split'], 'train')

    def test_cpu_symbolic_training_checkpoint_and_paired_ci(self):
        model = SymbolicMarkovModel(seed=9).fit([[60, 62, 64, 65], [60, 64, 67, 64]])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'model.json'
            model.save(path)
            loaded = SymbolicMarkovModel.load(path)
            self.assertEqual(model.training_hash, loaded.training_hash)
            self.assertEqual(len(loaded.generate(8)), 8)
        report = evaluate_pair([0, 0, 1], [1, 0, 1], repetitions=200)
        self.assertEqual(report['n'], 3)
        self.assertLessEqual(report['ci95'][0], report['ci95'][1])


if __name__ == '__main__':
    unittest.main()
