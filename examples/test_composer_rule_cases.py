from copy import deepcopy
import importlib.util
from pathlib import Path
import unittest

from Services.Composer import Plan, build_score
from examples.matrix_audit import checked_matrix as rule_matrix


_FORMAL_KINDS = ('pitch', 'melodic', 'vertical', 'sonority', 'leap-recovery')
_PARAMETER_CHANGES = (
    {'modulo_octave': False},
    {'allowed': [-5]},
    {'parts': ['held', 'x']},
    {'allowed': [[67, 65, 66]]},
    {'parts': ['y']},
)


def _existing_cases():
    path = Path(__file__).parents[1] / 'Services' / 'Composer' / 'test_generator_rules.py'
    spec = importlib.util.spec_from_file_location('composer_formal_rule_samples', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.formal_audit_cases()


def _rows(report):
    return {kind: row for kind, row in report['rows'].items() if row['checks']}


class FormalRuleCaseMatrix(unittest.TestCase):
    def setUp(self):
        self.cases = _existing_cases()
        self.plan, self.score, self.harmony = self.cases['boundary']

    def test_one_note_changes_truth_without_changing_declaration_coverage(self):
        good = rule_matrix(*self.cases['boundary'])
        bad = rule_matrix(*self.cases['one_note'])
        self.assertEqual(good['plan_sha256'], bad['plan_sha256'])
        self.assertNotEqual(good['score_sha256'], bad['score_sha256'])
        declarations = set()
        for kind in _FORMAL_KINDS:
            with self.subTest(rule=kind):
                before, = good['rows'][kind]['checks']
                after, = bad['rows'][kind]['checks']
                self.assertIsNotNone(before['declaration'])
                self.assertEqual(before['declaration'], after['declaration'])
                self.assertEqual((before['truth'], after['truth']), (True, False))
                declarations.add(before['declaration'])
        self.assertEqual(len(declarations), len(_FORMAL_KINDS))

    def test_positive_and_boundary_are_true_at_section_edge(self):
        report = rule_matrix(self.plan, self.score, self.harmony)
        for kind in _FORMAL_KINDS:
            with self.subTest(rule=kind):
                row = report['rows'][kind]['checks'][0]
                self.assertTrue(row['truth'])
                self.assertEqual(row['count'], 1)
                self.assertEqual(row['violations'], 0)
                self.assertEqual(row['instances'][0]['start'], [1, 1])
                self.assertEqual(row['audit'], report['audit'])

    def test_minimal_violation_changes_each_rule_to_false(self):
        report = rule_matrix(*self.cases['one_note'])
        for kind in _FORMAL_KINDS:
            with self.subTest(rule=kind):
                row = report['rows'][kind]['checks'][0]
                self.assertFalse(row['truth'])
                self.assertEqual((row['count'], row['violations']), (1, 1))
                self.assertEqual(row['instances'][0]['start'], [1, 1])

    def test_parameter_tamper_only_changes_the_target_rule(self):
        for index, change in enumerate(_PARAMETER_CHANGES):
            data = deepcopy(self.plan.data)
            target = data['rules'][index]
            target.update(change)
            report = rule_matrix(Plan.restore(data), self.score, self.harmony)
            rows = _rows(report)
            false_rules = {kind for kind in _FORMAL_KINDS if rows[kind]['checks'][0]['truth'] is False}
            with self.subTest(rule=_FORMAL_KINDS[index], change=change):
                self.assertEqual(false_rules, {_FORMAL_KINDS[index]})
                self.assertEqual(rows[_FORMAL_KINDS[index]]['checks'][0]['violations'], 1)
                self.assertEqual(report['compliance'], 'failed')

    def test_score_tamper_triggers_each_rule_without_invalid_score_shape(self):
        mutations = {
            'pitch': (0, 1, {'letter': 'D', 'alter': 0, 'octave': 4}),
            'melodic': (0, 1, {'letter': 'D', 'alter': 0, 'octave': 4}),
            'vertical': (0, 1, {'letter': 'D', 'alter': 0, 'octave': 4}),
            'sonority': (0, 1, {'letter': 'D', 'alter': 0, 'octave': 4}),
            'leap-recovery': (0, 2, {'letter': 'G', 'alter': 0, 'octave': 4}),
        }
        for kind, (voice, event, pitch) in mutations.items():
            score = deepcopy(self.score)
            score['voices'][voice][event]['pitch'] = pitch
            report = rule_matrix(self.plan, score, self.harmony)
            row = report['rows'][kind]['checks'][0]
            with self.subTest(rule=kind, pitch=pitch):
                self.assertFalse(row['truth'])
                self.assertEqual(row['violations'], 1)
                self.assertEqual(row['count'], 1)
                self.assertEqual(report['score_sha256'], rule_matrix(self.plan, score, self.harmony)['score_sha256'])

    def test_no_applicable_events_are_reported_as_missing(self):
        score = build_score([[60, None, 64], [60, 67, 67], [67, 67, 67]])
        report = rule_matrix(self.plan, score, self.harmony)
        missing = {(row['rule'], row['reason']) for row in report['missing']}
        rule_ids = {rule['kind']: rule['id'] for rule in self.plan.data['rules']}
        for kind in _FORMAL_KINDS:
            with self.subTest(rule=kind):
                self.assertIn((rule_ids[kind], 'no_applicable_events'), missing)
                row = report['rows'][kind]['checks'][0]
                self.assertEqual((row['count'], row['truth'], row['cost']), (0, None, None))
                self.assertEqual(row['audit'], report['audit'])
        self.assertEqual(report['compliance'], 'incomplete')

    def test_weighted_case_preserves_actual_hits_and_rational_cost(self):
        report = rule_matrix(*self.cases['weighted'])
        expected = {'pitch': (3, [6, 7]), 'melodic': (2, [4, 7]),
                    'vertical': (3, [6, 7]), 'sonority': (3, [6, 7]),
                    'leap-recovery': (2, [4, 7])}
        for kind, (hits, cost) in expected.items():
            row = report['rows'][kind]['checks'][0]
            with self.subTest(rule=kind):
                self.assertFalse(row['truth'])
                self.assertEqual((row['count'], row['violations'], row['cost']), (hits, hits, cost))
                self.assertEqual(row['audit'], report['audit'])


if __name__ == '__main__':
    unittest.main()
