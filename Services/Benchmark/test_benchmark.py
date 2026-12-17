"""Real integration checks for the Benchmark SDK; no mocked Composer or IO."""

import copy
import json
import tempfile
import unittest
from pathlib import Path

from benchmark import (Benchmark, BenchmarkError, SymbolicMarkovModel, audit_candidate,
                       evaluate_pair, make_preferences, make_sft, make_task, validate_corpus)
from Services.Composer.generator_plan import Plan
from Services.Composer.composer import build_score


class BenchmarkIntegration(unittest.TestCase):
    def setUp(self):
        self.plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                         parts={'lead': (60, 72), 'bass': (48, 60)}).progression([(2, 'I')])
        self.score = build_score([[64, 67], [48, 48]])
        self.task = make_task('train-1', 'constrained_generation', self.plan.data,
                              source_group='generated-a', split='train', rules=['range'],
                              target=None)
        self.task['input']['plan'] = self.plan
        self.task['harmony'] = ['I']

    def test_melodic_range_positive_negative_boundary_and_missing_input(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'melody': (60, 72)})
        task = make_task('melody-range', 'constrained_generation', plan,
                         source_group='range-family', split='train', rules=['range'], harmony=['I'])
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
        missing = {'version': 1, 'voices': [[{'pitch': None, 'duration': [1, 1]}]]}
        self.assertFalse(audit_candidate(self.task, missing).parseable)

    def test_external_musicxml_is_reparsed_for_scoring(self):
        from benchmark import ROOT
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'upper': (0, 127), 'lower': (0, 127)})
        task = make_task('external-xml', 'constrained_generation', plan,
                         source_group='fixture-example', split='train', rules=['range'], harmony=['I'])
        xml_path = ROOT / 'Services' / 'IO' / 'fixtures' / 'duet-two-parts.musicxml'
        result = audit_candidate(task, xml_path, input_format='musicxml')
        self.assertTrue(result.parseable)
        self.assertEqual(result.projection['lost_fields'], [])

    def test_satb_v7_to_i_composer_reference(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('close', 1)],
                    parts={'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}).progression(
                        [(1, 'V7'), (1, 'I')], cadence='perfectAuthentic', chorale=True)
        score = build_score([[71, 72], [65, 64], [62, 60], [43, 48]])
        from Services.Composer.generator_check import verify_plan
        report = verify_plan(plan, score, ['V7', 'I'])
        self.assertEqual(report['status'], 'passed')
        changed = copy.deepcopy(score)
        changed['voices'][1][1]['pitch'] = {'letter': 'G', 'alter': 0, 'octave': 4}
        self.assertEqual(verify_plan(plan, changed, ['V7', 'I'])['status'], 'failed')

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
        self.task['locked_event_ids'] = [parent['voices'][0][0]['id']]
        changed = copy.deepcopy(parent)
        changed['voices'][0][0]['pitch'] = {'letter': 'D', 'alter': 0, 'octave': 4}
        result = audit_candidate(self.task, changed)
        self.assertEqual(result.reward, 0.0)
        self.assertIn('locked_event_modified', {x['kind'] for x in result.counterexamples})

    def test_train_only_exports_and_split_leakage_rejected(self):
        self.assertEqual(len(make_sft(self.task, [{'score': self.score}])), 1)
        self.assertIsNone(make_preferences(self.task, {'score': self.score}, {'score': self.score}))
        self.task['split'] = 'test'
        with self.assertRaises(BenchmarkError):
            make_sft(self.task, [{'score': self.score}])
        tasks = [dict(self.task, task_id=f'x-{i}', domain=f'd{i}', split=split)
                 for i, split in enumerate(('train', 'dev', 'test'))]
        tasks[1]['source_group'] = tasks[0]['source_group']
        with self.assertRaises(BenchmarkError):
            validate_corpus(tasks)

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
