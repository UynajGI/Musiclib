from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Plan, acceptance, audit_generator, bass_on_root, build_score,
                               check_coverage, composer as c, generator_certificate, section_cadence)
from Services.Composer.generator_harmony import suspension
from Services.Composer.test_chorale_regions import chorale_region_audit_cases
from Services.Composer.test_upgrade import pedal_audit_cases
from examples.composer_rule_matrix import rule_matrix


def _pair():
    return Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'top': (40, 79), 'bass': (40, 79)})


def _change(score, voice, index, key):
    result = deepcopy(score)
    result['voices'][voice][index]['pitch'] = build_score([[key]])['voices'][0][0]['pitch']
    return result


class HarmonyMatrix(unittest.TestCase):
    def checked(self, plan, score, harmony, failed, *, audit=None):
        if audit is None and (root := os.environ.get('COMPOSER_LEAN_ROOT')):
            with TemporaryDirectory() as tmp:
                audit = audit_generator(plan, score, harmony, Path(tmp) / 'Harmony.lean', Path(root))
        report = rule_matrix(plan, score, harmony, audit=audit)
        for field in ('unmapped_rules', 'unlinked_declarations', 'unlinked_scope', 'missing', 'missing_controls'):
            self.assertEqual(report[field], [], field)
        checks: dict[str, dict] = {}
        for kind, row in report['rows'].items():
            if not row['checks'] or kind in ('range', 'form_length'):
                continue
            self.assertEqual((row['support'], row['program']), ('certificate', 'evaluated'), kind)
            self.assertIn('score', row['scope'], kind)
            for check in row['checks']:
                name = check['declaration'].removesuffix('_checked')
                self.assertNotIn(name, checks)
                checks[name] = check
                self.assertEqual(check['rule']['kind'], kind)
                self.assertGreater(check['count'], 0)
                self.assertEqual(check['count'], len(check['instances']))
                self.assertEqual(check['cost'], [0, 1])
                self.assertEqual(check['audit'], 'external_report_checked' if audit else 'pending')
                if audit:
                    self.assertEqual(check['axioms'], audit['axioms']['ComposerProof.' + check['declaration']])
                self.assertEqual(check['violations'], int(not check['truth']))
        self.assertEqual({name for name, row in checks.items() if row['truth'] is False}, failed)
        self.assertEqual(report['compliance'], 'failed' if failed else 'passed', report['violations'])
        return report, checks

    def test_root_at_harmonic_boundary_and_at_other_attacks(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'top': (40, 79), 'bass': (40, 79)})
        plan = base.require(bass_on_root('bass'))
        score = build_score([[64, 64, 67, 67], [dict(pitch=48, duration=[3, 1]), 48]])
        harmony = ['I', 'I']
        report, rows = self.checked(plan, score, harmony, set())
        self.assertEqual(rows['root_1']['rule']['parameters']['downbeats'], [[0, 1], [2, 1]])
        self.assertEqual([i['bass'] for i in rows['bass']['instances']], [48, 48])
        self.assertEqual(report['rows']['root_schedule']['scope'], ['projected'])
        self.assertEqual(report['rows']['actual_bass']['checks'][0]['declaration'], 'bass_checked')
        self.checked(plan, _change(score, 0, 2, 43), harmony, {'bass'})
        self.checked(plan, _change(score, 1, 1, 52), harmony, {'root_1'})
        other, _ = self.checked(base.require(bass_on_root('top')), score, harmony, {'root_0'})
        self.assertEqual(report['score_sha256'], other['score_sha256'])
        self.assertNotEqual(report['plan_sha256'], other['plan_sha256'])

    def test_actual_bass_plan_parameter_tamper_keeps_declaration(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'top': (40, 79), 'bass': (40, 79)})
        plan = base.require(bass_on_root('bass'))
        score = build_score([[64, 67], [48, 48]])
        harmony = ['I']
        report, rows = self.checked(plan, score, harmony, set())
        changed_data = plan.data
        changed_data['key'] = 'G major'
        changed = Plan.restore(changed_data)
        changed_report, changed_rows = self.checked(changed, score, harmony, {'bass', 'root_1'})
        self.assertEqual(report['score_sha256'], changed_report['score_sha256'])
        self.assertNotEqual(report['plan_sha256'], changed_report['plan_sha256'])
        self.assertEqual(changed_rows['bass']['declaration'], 'bass_checked')
        self.assertEqual(changed_rows['bass']['rule']['parameters']['schedule'][0]['root'], 7)
        self.assertEqual(changed_rows['bass']['instances'][0]['bass'], 48)
        self.assertEqual(changed_rows['bass']['instances'][0]['outside'], [64, 48])

    def test_inversion_and_bass_window(self):
        score = build_score([[67, 67], [52, 52]])
        plan = _pair().progression([(2, 'I@1')])
        report, rows = self.checked(plan, score, ['I@1'], set())
        self.assertEqual(rows['span_0']['instances'][0]['analysis']['inversion'], 1)
        self.assertEqual(rows['span_0']['rule']['kind'], 'sonority_and_inversion')
        for kind in ('function', 'resolution', 'cadence'):
            self.assertEqual(report['rows'][kind]['program'], 'not_reported')
            self.assertEqual(report['rows'][kind]['scope'], [])
        self.checked(_pair().progression([(2, 'I')]), score, ['I'], {'span_0'})
        _, rows = self.checked(plan, _change(score, 1, 1, 48), ['I@1'], {'span_0'})
        windows = rows['span_0']['instances'][0]['bass_windows']
        self.assertEqual([(w['start'], w['valid']) for w in windows], [([0, 1], True), ([1, 1], False)])
        self.checked(plan, _change(score, 0, 0, 66), ['I@1'], {'span_0'})

    def test_function_and_leading_tone_are_independent(self):
        plan = _pair().progression([(1, 'V'), (1, 'I')])
        score = build_score([[71, 72], [55, 48]])
        harmony = ['V', 'I']
        _, rows = self.checked(plan, score, harmony, set())
        self.assertEqual(rows['resolution_1_0']['instances'][0]['events'], score['voices'][0])
        self.assertEqual(rows['function_1']['rule']['parameters']['beat'], [1, 1])
        self.checked(plan, _change(score, 0, 1, 67), harmony, {'resolution_1_0'})
        other = build_score([[67, 65], [55, 53]])
        progression = [(1, 'V'), (1, 'IV')]
        self.checked(_pair().progression(progression), other, ['V', 'IV'], {'function_1'})
        relaxed = _pair().progression(progression, functional=False)
        report, rows = self.checked(relaxed, other, ['V', 'IV'], set())
        self.assertFalse(report['rows']['function']['checks'])
        self.assertNotIn('function_1', report['scope']['score'])
        self.assertIn('resolution_1_0', rows)

    def test_harmony_parameter_changes_isolate_function_and_resolution(self):
        for name, top, original, changed in [
            ('function_1', [67, 72], ['V', 'I'], ['V', 'IV@2']),
            ('resolution_1_0', [71, 67], ['iii@1', 'I'], ['V', 'I']),
        ]:
            with self.subTest(declaration=name):
                score = build_score([top, [55, 48]])
                before = _pair().progression([(1, symbol) for symbol in original])
                after = _pair().progression([(1, symbol) for symbol in changed])
                good, valid = self.checked(before, score, original, set())
                bad, invalid = self.checked(after, score, changed, {name})
                self.assertEqual(good['score_sha256'], bad['score_sha256'])
                self.assertNotEqual(good['plan_sha256'], bad['plan_sha256'])
                self.assertEqual(valid[name]['declaration'], invalid[name]['declaration'])
                self.assertEqual((valid[name]['count'], invalid[name]['count']), (1, 1))
                self.assertTrue(invalid['resolution_1_1']['truth'])

    def test_global_and_section_cadence(self):
        plan = _pair().progression([(1, 'V'), (1, 'I')], cadence='perfectAuthentic')
        both = section_cadence(plan, 'A', 'perfectAuthentic')
        score = build_score([[67, 72], [55, 48]])
        harmony = ['V', 'I']
        report, rows = self.checked(both, score, harmony, set())
        self.assertEqual(rows['cadence']['rule']['parameters']['form'], 'perfectAuthentic')
        self.assertEqual(rows['section_cadence_0']['rule']['parameters']['section'], 'A')
        self.assertEqual(report['rows']['section_bounds_and_chord_domains']['scope'], ['projected'])
        progression = [(1, 'V'), (1, 'I')]
        separate = section_cadence(_pair().progression(progression), 'A', 'imperfectAuthentic')
        self.checked(separate, score, harmony, {'section_cadence_0'})
        self.checked(_pair().progression(progression, cadence='imperfectAuthentic'), score, harmony, {'cadence'})
        self.checked(both, _change(score, 0, 1, 67), harmony, {'section_cadence_0', 'cadence'})

    def test_suspension_must_hold_across_the_boundary(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={p: (40, 79) for p in 'satb'})
        base = base.progression([(2, 'V7'), (2, 'I')], chorale='figured')
        plan = suspension(base, 's', slot=1)
        others: list[list[dict | int | None]] = [
            [dict(pitch=k, duration=[2, 1]) for k in pair] for pair in ((71, 72), (62, 67), (55, 48))]
        score = build_score([[dict(pitch=77, duration=[3, 1]), 76], *others])
        harmony = ['V7', 'I']
        report, rows = self.checked(plan, score, harmony, set())
        self.assertEqual(rows['suspension_1_0']['rule']['parameters']['beat'], [2, 1])
        self.assertEqual(rows['resolution_1_0']['instances'][0]['events'], score['voices'][0])
        self.assertEqual(rows['span_1']['instances'][0]['outside'], [77])
        self.assertEqual(report['rows']['figure_resolution']['scope'], ['python_only'])
        failed = {'suspension_1_0', 'resolution_1_0', 'span_1'}
        reattack = build_score([[dict(pitch=77, duration=[2, 1]), 77, 76], *others])
        self.checked(plan, reattack, harmony, failed)
        self.checked(plan, _change(score, 0, 1, 75), harmony, failed)
        self.checked(suspension(base, 'a', slot=1), score, harmony,
                     {'suspension_1_1', 'resolution_1_1', 'resolution_1_0', 'span_1'})

    def test_strict_satb_and_regional_scope(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={p: (40, 79) for p in 'satb'})
        progression = [(1, 'V'), (1, 'I')]
        score = build_score([[71, 72], [67, 64], [62, 60], [55, 48]])
        harmony = ['V', 'I']
        for form, scope in ((None, 'Harmony.checks'), ('perfectAuthentic', 'Harmony.cadentialScore')):
            plan = base.progression(progression, chorale=True, cadence=form)
            report, rows = self.checked(plan, score, harmony, set())
            self.assertEqual(rows['chorale']['rule']['kind'], 'strict_satb')
            self.assertIn(scope, report['scope']['score'])
            self.assertEqual(report['rows']['cadence']['scope'], [])
        self.checked(base.progression(progression, chorale=True, cadence='imperfectAuthentic'),
                     score, harmony, {'chorale'})
        self.checked(plan, _change(score, 1, 1, 63), harmony, {'chorale'})
        cases: list[tuple[Plan, dict, list[str]]] = list(chorale_region_audit_cases())
        regional, _ = self.checked(*cases[0], failed=set())
        self.assertIn('regionalChorale', regional['scope']['score'])
        self.checked(*cases[3], failed={'chorale'})

    def test_continuous_pedal_and_separate_harmonic_bass(self):
        cases: dict[str, tuple[Plan, dict, list[str]]] = pedal_audit_cases()
        _, rows = self.checked(*cases['pedal'], failed=set())
        self.assertEqual(rows['pedal_bass']['rule']['parameters']['part'], 'pedal')
        self.assertEqual(len(rows['pedal_bass']['instances'][0]['events']), 1)
        self.checked(*cases['root'], failed={'pedal_bass', 'material_1'})
        self.checked(*cases['register'], failed={'pedal_bass'})
        self.checked(*cases['inversion'], failed={'material_0', 'span_1', 'function_1', 'function_2', 'resolution_2_0'})

    def test_pedal_bass_plan_parameter_tamper_keeps_declaration(self):
        plan, score, harmony = pedal_audit_cases()['pedal']
        report, rows = self.checked(plan, score, harmony, set())
        changed_data = plan.data
        changed_data['track'][-1]['key'] = 'G major'
        changed = Plan.restore(changed_data)
        changed_report, changed_rows = self.checked(
            changed, score, harmony, {'material_0', 'span_2', 'pedal_bass', 'function_2'})
        self.assertEqual(report['score_sha256'], changed_report['score_sha256'])
        self.assertNotEqual(report['plan_sha256'], changed_report['plan_sha256'])
        row = changed_rows['pedal_bass']
        self.assertEqual(row['declaration'], 'pedal_bass_checked')
        self.assertEqual(row['rule']['parameters'], {'part': 'pedal'})
        self.assertEqual(row['instances'][0]['checks'][1]['kind'], 'pedal_return')
        self.assertFalse(row['instances'][0]['checks'][1]['valid'])
        self.assertEqual(row['violations'], 1)

    def test_tampered_certificate_scope_parameters_and_score(self):
        plan = _pair().progression([(1, 'V'), (1, 'I')], cadence='perfectAuthentic')
        score = build_score([[67, 72], [55, 48]])
        harmony = ['V', 'I']
        other = _change(score, 0, 1, 67)
        proof = generator_certificate(plan, score, harmony)
        for name in ('cadence', 'function_1', 'resolution_1_0', 'span_1'):
            with self.subTest(omitted=name), self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                check_coverage(plan, proof['source'].replace(f'theorem {name}_checked', 'theorem unrelated'))
        if not (root := os.environ.get('COMPOSER_LEAN_ROOT')):
            return
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / 'Cadence.lean'
            audit = audit_generator(plan, score, harmony, target, Path(root))
            self.checked(plan, score, harmony, set(), audit=audit)
            missing = deepcopy(audit)
            missing['scope']['score'].remove('cadence')
            changed = _pair().progression([(1, 'V'), (1, 'I')], cadence='imperfectAuthentic')
            for p, s, evidence in ((plan, score, missing), (changed, score, audit), (plan, other, audit)):
                with self.assertRaisesRegex(ValueError, 'audit does not match'):
                    rule_matrix(p, s, harmony, audit=evidence)
            for old, new in [('.perfectAuthentic', '.imperfectAuthentic'),
                             (c.lean_score_literal(score), c.lean_score_literal(other))]:
                self.assertIn(old, audit['source'])
                with self.assertRaisesRegex(ValueError, 'Lean failed'):
                    acceptance.audit(audit['source'].replace(old, new, 1), target, Path(root), audit['expected'])
