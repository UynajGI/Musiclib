from copy import deepcopy
from fractions import Fraction
import unittest

from Services.Composer import Plan, build_score, music_rule, parallel_perfect_rule
from examples.matrix_audit import checked_matrix as rule_matrix


def _part(meter, bounds):
    base = Plan(key='C major', meter=meter, sections=[('A', 1)], parts={'x': bounds})
    return base.require(music_rule('notes', 'pitch', 'x', allowed=[59, 60, 62, 72, 73]))


def _mode(cycle):
    base = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={'x': (60, 74)})
    return base.mode('x', degrees={'Sa': 0, 'Re': 2, 'alt': 0}, ascending=['Sa', 'Re'],
                     descending=['Re', 'Sa', 'alt'], cycle=cycle, landing='Sa')


def _pair():
    return Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'hi': (60, 74), 'bass': (48, 60)})


class FoundationMatrix(unittest.TestCase):
    def check_tampering(self, kind, declaration, plan, score, changed_plan, changed_score):
        good = rule_matrix(plan, score, ['I'])
        parameter = rule_matrix(changed_plan, score, ['I'])
        edited = rule_matrix(plan, changed_score, ['I'])
        self.assertEqual(good['plan_sha256'], edited['plan_sha256'])
        self.assertEqual(good['score_sha256'], parameter['score_sha256'])
        self.assertNotEqual(good['plan_sha256'], parameter['plan_sha256'])
        self.assertNotEqual(good['score_sha256'], edited['score_sha256'])
        checks = []
        for report, valid in ((good, True), (parameter, False), (edited, False)):
            self.assertEqual(report['compliance'], 'passed' if valid else 'failed')
            row = report['rows'][kind]
            self.assertEqual((row['program'], row['audit']), ('evaluated', report['audit']))
            self.assertIn('projected' if kind in ('native_path_and_cycle', 'range') else 'score', row['scope'])
            check, = row['checks']
            self.assertEqual(check['declaration'], declaration)
            self.assertIs(check['truth'], valid)
            self.assertEqual(check['violations'], int(not valid))
            self.assertEqual(check['cost'], [0, 1])
            self.assertGreater(check['count'], 0)
            checks.append(check)
        return checks

    def test_species_motion_and_perfect_count_at_exact_limits(self):
        base = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={'cp': (65, 76), 'cf': (60, 62)})
        plan = base.first_species('cp', cantus='cf', max_perfect=2, motion=(2, 2))
        lower = base.first_species('cp', cantus='cf', max_perfect=1, motion=(2, 2))
        score = build_score([[72, 71, 72], [60, 62, 60]])
        wider = build_score([[72, 70, 72], [60, 62, 60]])
        good, changed, bad = self.check_tampering('first_species', 'first_species_checked', plan, score, lower, wider)
        self.assertEqual(good['count'], 6)
        self.assertEqual(good['rule']['motion'], [2, 2])
        self.assertEqual(changed['rule']['max_perfect'], 1)
        for row, reason in ((changed, 'species_perfect'), (bad, 'species_motion')):
            self.assertEqual([item['kind'] for item in row['instances'] if not item['valid']], [reason])
        missing = build_score([[72, 71, None], [60, 62, 60]])
        check, = rule_matrix(plan, missing, ['I'])['rows']['first_species']['checks']
        self.assertEqual((check['truth'], check['violations'], check['count']), (False, 1, 1))
        self.assertEqual(check['instances'][0]['kind'], 'species_alignment')

    def test_native_cycle_onsets_and_degree_identity(self):
        score = build_score([[dict(pitch=k, source=dict(degree=d)) for k, d in [(60, 'Sa'), (62, 'Re'), (60, 'Sa')]]])
        alternate = deepcopy(score)
        alternate['voices'][0][2]['source']['degree'] = 'alt'
        good, changed, bad = self.check_tampering('native_path_and_cycle', 'mode_checked', _mode(2), score,
                                                  _mode(1), alternate)
        self.assertEqual([item['landing'] for item in good['instances']], [True, False, True])
        self.assertEqual([item['landing'] for item in changed['instances']], [True, True, True])
        for row, beat in ((changed, 1), (bad, 2)):
            item, = [event for event in row['instances'] if not event['valid']]
            self.assertEqual(item['onset'], [beat, 1])
        self.assertIn('alt', bad['instances'][-1]['allowed'])
        self.assertEqual(bad['instances'][-1]['key'], 60)
        silent = rule_matrix(_mode(2), build_score([[None, None, None]]), ['I'])
        self.assertIn(dict(rule='mode', reason='no_applicable_events'), silent['missing'])
        check, = silent['rows']['native_path_and_cycle']['checks']
        self.assertEqual((check['count'], check['truth'], check['cost']), (0, None, None))

    def test_form_counts_fractional_rests_and_notes(self):
        plan = _part((3, 4), (60, 72))
        longer = _part((4, 4), (60, 72))
        score = build_score([[dict(pitch=60, duration=[1, 2]), dict(pitch=None, duration=[3, 2]), 72]])
        shorter = deepcopy(score)
        shorter['voices'][0][1]['duration'] = [1, 1]
        good, changed, bad = self.check_tampering('form_length', 'form_checked', plan, score, longer, shorter)
        self.assertEqual(good['rule']['parameters']['expected'], [3, 1])
        self.assertEqual(good['count'], 1)
        for check, expected, actual in ((changed, [4, 1], [3, 1]), (bad, [3, 1], [5, 2])):
            finding, = check['findings']
            self.assertEqual((finding['expected'], finding['actual']), (expected, [actual]))
            self.assertEqual(check['instances'], [dict(part='x', total=actual)])

    def test_range_includes_both_limits_and_ignores_rests(self):
        plan = _part((3, 4), (60, 72))
        narrow = _part((3, 4), (61, 72))
        score = build_score([[60, None, 72]])
        higher = build_score([[60, None, 73]])
        good, changed, bad = self.check_tampering('range', 'allocation_checked', plan, score, narrow, higher)
        self.assertEqual(good['count'], 2)
        for check, index, key in ((changed, 0, 60), (bad, 2, 73)):
            finding, = check['findings']
            self.assertEqual((finding['event'], finding['key']), (score['voices'][0][index]['id'], key))
        silent = rule_matrix(plan, build_score([[None, None, None]]), ['I'])
        check, = silent['rows']['range']['checks']
        self.assertEqual((check['count'], check['truth'], check['cost']), (0, None, None))
        self.assertEqual(silent['rows']['range']['program'], 'incomplete')
        self.assertIn(dict(rule='range', reason='no_applicable_events'), silent['missing'])
        self.assertEqual([(x['part'], x['index'], x['key']) for x in good['instances']], [('x', 0, 60), ('x', 2, 72)])

    def test_base_instances_keep_voice_and_event_identity(self):
        score = build_score([[60, 62], [None, dict(pitch=48, duration=[1, 2])]])
        rows = rule_matrix(_pair(), score, ['I'])['rows']
        form, = rows['form_length']['checks']
        pitches, = rows['range']['checks']
        self.assertEqual((form['count'], pitches['count']), (2, 3))
        self.assertCountEqual([(item['part'], item['total']) for item in form['instances']],
                              [('hi', [2, 1]), ('bass', [3, 2])])
        self.assertCountEqual([(item['part'], item['index'], item['key']) for item in pitches['instances']],
                              [('hi', 0, 60), ('hi', 1, 62), ('bass', 1, 48)])

    def test_parallel_perfect_at_shared_attack_and_weight_tampering(self):
        base = _pair()
        rule = parallel_perfect_rule('chorale')
        hard = base.require(rule)
        clean = build_score([[60, 62], [48, 48]])
        parallel = build_score([[60, 62], [48, 50]])
        good = rule_matrix(hard, clean, ['I'])
        bad = rule_matrix(hard, parallel, ['I'])
        self.assertEqual(good['plan_sha256'], bad['plan_sha256'])
        self.assertNotEqual(good['score_sha256'], bad['score_sha256'])
        self.assertEqual((good['compliance'], bad['compliance']), ('passed', 'failed'))
        before, = good['rows']['parallel-perfect']['checks']
        after, = bad['rows']['parallel-perfect']['checks']
        self.assertEqual((before['count'], before['truth'], before['violations']), (1, True, 0))
        self.assertEqual((after['count'], after['truth'], after['violations']), (1, False, 1))
        self.assertEqual(after['declaration'], 'pair_1_0_checked')
        self.assertEqual(after['findings'][0]['start'], [1, 1])
        for numerator in (2, 3):
            plan = base.prefer(rule, Fraction(numerator, 7))
            soft = rule_matrix(plan, parallel, ['I'])
            self.assertEqual(soft['score_sha256'], bad['score_sha256'])
            self.assertNotEqual(soft['plan_sha256'], bad['plan_sha256'])
            self.assertEqual(soft['compliance'], 'passed')
            check, = soft['rows']['parallel-perfect']['checks']
            self.assertEqual(check['findings'], after['findings'])
            self.assertEqual((check['truth'], check['violations'], check['cost']), (False, 1, [numerator, 7]))

    def test_parallel_requires_both_voices_to_reattack(self):
        plan = _pair().require(parallel_perfect_rule('palestrina'))
        for bass in ([48, None], [dict(pitch=48, duration=[2, 1])]):
            with self.subTest(bass=bass):
                report = rule_matrix(plan, build_score([[60, 62], bass]), ['I'])
                check, = report['rows']['parallel-perfect']['checks']
                self.assertEqual((check['count'], check['truth'], check['cost']), (0, None, None))
                self.assertIn(dict(rule='parallel-perfect', parts=['hi', 'bass'], reason='no_applicable_events'),
                              report['missing'])
                self.assertEqual(report['compliance'], 'incomplete')


if __name__ == '__main__':
    unittest.main()
