import copy
import unittest

from Services.Composer.composer import build_score
from Services.Benchmark.reporting import authorized_sequences, paired_records
from Services.Benchmark.benchmark import BenchmarkError


class ReportingIntegration(unittest.TestCase):
    def test_training_content_is_bound_to_authorized_voices(self):
        approved = [{'task_id': 'train', 'target': build_score([[60, 62], [48, 48]])}]
        rows = [{'task_id': 'train', 'pitches': notes} for notes in [[60, 62], [48, 48]]]
        self.assertEqual(authorized_sequences(rows, approved), [[60, 62], [48, 48]])
        for change in ({'pitches': [70, 75]}, {'task_id': 'dev'}):
            with self.assertRaises(BenchmarkError):
                authorized_sequences([rows[0], {**rows[1], **change}], approved)

    def test_missing_hard_instance_and_empty_rule_list(self):
        from Services.Benchmark.audit_reference import fixtures
        from Services.Benchmark.benchmark import audit_candidate, make_task
        _, plan, harmony, _, _ = list(fixtures())[1]
        task = make_task('single', 'constrained_generation', plan, source_group='a', split='dev',
                         rules=['steps'], harmony=harmony)
        single = build_score([[{'pitch': 60, 'duration': [3, 1]}]])
        result = audit_candidate(task, single)
        self.assertEqual(result.coverage['not_applicable'], ['steps'])
        self.assertEqual(result.reward, 0)
        with self.assertRaises(BenchmarkError):
            audit_candidate(dict(task, rules=[]), single)

    def test_pair_by_id_and_require_equal_budgets(self):
        from Services.Benchmark.benchmark import digest
        records = [{'task_id': k, 'request': {'task_id': k, 'budget': {'max_retries': 0}},
                    'adapter': {'configuration': {'seed': 0}, 'configuration_hash': digest({'seed': 0})},
                    'score': {'reward': i}, 'task_hash': k} for i, k in enumerate(['a', 'b'])]
        other = list(reversed(copy.deepcopy(records)))
        groups = {'a': 'first', 'b': 'second'}
        self.assertEqual(paired_records(records, other, groups)['ci95'], [0, 0])
        other[0]['adapter'] = {'configuration': {'seed': 99}, 'configuration_hash': digest({'seed': 99})}
        with self.assertRaises(BenchmarkError):
            paired_records(records, other, groups)
        other[0]['adapter'] = records[1]['adapter']
        other[0]['request']['budget']['max_retries'] = 4
        with self.assertRaises(BenchmarkError):
            paired_records(records, other, groups)
        with self.assertRaises(BenchmarkError):
            paired_records(records, records[:1] * 2, groups)
