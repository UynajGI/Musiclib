from hashlib import sha256
import unittest

from Services.Composer import Grammar, Plan, build_score, generator_certificate
from examples.composer_rule_matrix import rule_matrix


_LEGACY_SOURCE_SHA256 = '158fe094dc2638c3bb45d07cfb9214f321fef2c4208b970e29048cbb676ffe8a'


def _legacy_structure_cases():
    base = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 72)})
    cases = {
        'texture': base.texture('x', 'A', 'melody'),
        'contour': base.contour('x', 'A', peak=1),
        'phrase': base.phrase('x', 'A', Grammar.bar(2, [(1, 'X(1) X(1)')])),
    }
    return {name: Plan.restore(dict(plan.data, version=1)) for name, plan in cases.items()}


class LegacyEvidenceMatrix(unittest.TestCase):
    def setUp(self):
        self.score = build_score([[60, 62]])
        self.harmony = ['I']

    def test_v1_structure_without_historical_declaration_is_undecided(self):
        for kind, plan in _legacy_structure_cases().items():
            with self.subTest(kind=kind):
                cert = generator_certificate(plan, self.score, self.harmony)
                self.assertEqual(cert['expected'], ['form_checked', 'allocation_checked'])
                self.assertEqual(sha256(cert['source'].encode()).hexdigest(), _LEGACY_SOURCE_SHA256)
                report = rule_matrix(plan, self.score, self.harmony)
                category = report['rows'][kind]
                row, = category['checks']
                rule = f'{kind}_0'
                self.assertEqual(report['compliance'], 'incomplete')
                self.assertIn(dict(rule=rule, reason='missing_declaration', declaration=rule + '_checked'),
                              report['missing'])
                self.assertEqual(row['count'], 1)
                self.assertIsNone(row['truth'])
                self.assertEqual(row['violations'], 0)
                self.assertIsNone(row['cost'])
                self.assertIsNone(row['declaration'])
                self.assertEqual(row['audit'], 'missing')
                self.assertEqual(row['source'], 'generator_structure.structural')
                self.assertEqual(row['instances'][0]['events'], self.score['voices'][0])
                self.assertEqual(category['program'], 'incomplete')

    def test_v1_grammar_without_historical_declaration_is_undecided(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 72)})
        plan = plan.require(Grammar.bar(2, [(1, 'X(1) X(1)')]), part='x', section='A')
        plan = Plan.restore(dict(plan.data, version=1))
        cert = generator_certificate(plan, self.score, self.harmony)
        self.assertEqual(cert['expected'], ['form_checked', 'allocation_checked'])
        self.assertEqual(sha256(cert['source'].encode()).hexdigest(), _LEGACY_SOURCE_SHA256)
        report = rule_matrix(plan, self.score, self.harmony)
        category = report['rows']['grammar']
        row, = category['checks']
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertIn(dict(rule='grammar_0', reason='missing_declaration', declaration='grammar_0_checked'),
                      report['missing'])
        self.assertEqual((row['count'], row['truth'], row['cost'], row['declaration']), (1, None, None, None))
        self.assertEqual((row['audit'], category['program'], category['scope']),
                         ('missing', 'incomplete', ['python_only']))

    def test_texture_uses_sustains_crossing_section_start(self):
        score = build_score([[dict(pitch=60, duration=[2, 1])]])
        for role, expected, compliance in (('melody', True, 'passed'), ('silent', False, 'failed')):
            with self.subTest(role=role):
                plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)],
                            parts={'x': (60, 64)}).texture('x', 'B', role)
                report = rule_matrix(plan, score, ['I', 'I'])
                row, = report['rows']['texture']['checks']
                self.assertEqual(report['compliance'], compliance)
                self.assertIs(row['truth'], expected)
                self.assertEqual(row['count'], 1)
                self.assertEqual(row['instances'][0]['events'], score['voices'][0])
                self.assertEqual(report['missing'], [])
                self.assertEqual(report['rows']['texture']['program'], 'evaluated')

    def test_sustained_rest_in_legacy_and_current_texture(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                    parts={'x': (60, 72), 'bass': (48, 48)}).texture('x', 'B', 'silent')
        score = build_score([[dict(pitch=None, duration=[4, 1])], [48] * 4])
        for version in (1, 2):
            target = Plan.restore(dict(plan.data, version=version))
            report = rule_matrix(target, score, ['I', 'I'])
            row, = report['rows']['texture']['checks']
            self.assertEqual(row['instances'][0]['events'], score['voices'][0])
            self.assertIs(row['truth'], None if version == 1 else True)
            self.assertEqual(report['compliance'], 'incomplete' if version == 1 else 'passed')

    def test_texture_excludes_events_touching_only_section_endpoints(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1), ('C', 1)],
                    parts={'x': (60, 64)}).texture('x', 'B', 'silent')
        score = build_score([[60, None, 64]])
        report = rule_matrix(plan, score, ['I'] * 3)
        row, = report['rows']['texture']['checks']
        self.assertEqual(report['compliance'], 'passed')
        self.assertEqual(row['instances'], [dict(start=[1, 1], end=[2, 1], events=score['voices'][0][1:2])])

    def test_current_structure_declaration_still_reports_checked_truth(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 72)})
        plan = plan.texture('x', 'A', 'melody')
        report = rule_matrix(plan, self.score, self.harmony)
        row, = report['rows']['texture']['checks']
        self.assertEqual(row['declaration'], 'texture_0_checked')
        self.assertIs(row['truth'], True)
        self.assertEqual(row['audit'], 'pending')
        self.assertEqual(report['compliance'], 'passed')
