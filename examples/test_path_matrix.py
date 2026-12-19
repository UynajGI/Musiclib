from copy import deepcopy
import unittest

from Services.Composer import Plan, build_score
from Services.Composer.test_path_proof import path_audit_cases
from examples.matrix_audit import checked_matrix as rule_matrix


_PATH_IDS = {
    'path_boundary': 'path_boundary',
    'path_breath': 'path_breath',
    'path_instrument_change': 'path_switch_0_1',
    'path_workload': 'path_workload_0',
    'path_playability': 'path_playability',
}


def _single_part(sections, beats, instrument):
    base = Plan(key='C major', meter=(beats, 4), sections=[(name, 1) for name in sections], parts={'x': (60, 60)})
    return base.tempo(60).ensemble({'x': dict(player='P', instrument=instrument)})


def _score(*events):
    return build_score([[dict(pitch=pitch, duration=[beats, 1]) for pitch, beats in events]])


def _free_line(plan):
    data = plan.data
    data['lines'] = {}
    return Plan.restore(data)


class PathMatrix(unittest.TestCase):
    def check_row(self, report, kind):
        row = report['rows'][kind]
        check, = row['checks']
        name = _PATH_IDS[kind]
        self.assertEqual(check['rule']['id'], name)
        self.assertEqual((check['declaration'], check['audit']), (name + '_checked', report['audit']))
        self.assertIn(name, report['scope']['score'])
        self.assertIn('score', row['scope'])
        self.assertNotIn(name + '_checked', report['unlinked_declarations'])
        self.assertNotIn(dict(scope='score', name=name), report['unlinked_scope'])
        self.assertEqual(check['count'], len(check['instances']))
        return check

    def check_missing(self, report, kind):
        check = self.check_row(report, kind)
        self.assertEqual((check['count'], check['truth'], check['cost'], check['violations']), (0, None, None, 0))
        self.assertIn(dict(rule=_PATH_IDS[kind], reason='no_applicable_events'), report['missing'])
        self.assertEqual(report['rows'][kind]['program'], 'incomplete')

    def check_tampering(self, kind, plan, score, harmony, changed_plan, changed_score):
        good = rule_matrix(plan, score, harmony)
        parameter = rule_matrix(changed_plan, score, harmony)
        edited = rule_matrix(plan, changed_score, harmony)
        self.assertEqual(good['plan_sha256'], edited['plan_sha256'])
        self.assertNotEqual(good['plan_sha256'], parameter['plan_sha256'])
        self.assertEqual(good['score_sha256'], parameter['score_sha256'])
        self.assertNotEqual(good['score_sha256'], edited['score_sha256'])
        checks = []
        for report, valid in ((good, True), (parameter, False), (edited, False)):
            self.assertEqual(report['compliance'], 'passed' if valid else 'failed')
            self.assertEqual([hit['kind'] for hit in report['violations']], [] if valid else [kind + ':P'])
            target = self.check_row(report, kind)
            summary = self.check_row(report, 'path_playability')
            for check in (target, summary):
                self.assertIs(check['truth'], valid)
                self.assertEqual(check['violations'], int(not valid))
                self.assertGreater(check['count'], 0)
                self.assertEqual(check['cost'], [0, 1])
            failures = [item['kind'] for item in summary['instances'] if not item['valid']]
            self.assertEqual(failures, [] if valid else [kind])
            checks.append(target)
        return checks

    def test_score_and_projection_scopes_on_repeated_route(self):
        plan, score, harmony = path_audit_cases()['boundary']
        plan = _free_line(plan).workload(player='P', window_ms=12000, max_active_ms=2500)
        report = rule_matrix(plan, score, harmony)
        self.assertEqual(report['compliance'], 'passed')
        self.assertEqual(report['unlinked_declarations'], [])
        self.assertEqual(report['unlinked_scope'], [])
        for kind in _PATH_IDS:
            with self.subTest(kind=kind):
                check = self.check_row(report, kind)
                self.assertIs(check['truth'], True)
                self.assertEqual(report['rows'][kind]['program'], 'evaluated')
        for kind in ('media_path_section_bounds', 'performance_clock'):
            self.assertIn('projected', report['rows'][kind]['scope'])
        boundaries = report['rows']['path_boundary']['checks'][0]['instances']
        self.assertEqual([(item['index'], item['section']) for item in boundaries], [(0, 'A'), (1, 'B'), (2, 'A')])
        self.assertEqual(boundaries[0]['event'], boundaries[2]['event'])

    def test_boundary_exact_end_and_crossing_on_selected_section(self):
        base = _single_part('ABCDE', 4, 'flute')
        edges = [('A', 'B'), ('A', 'D')]
        plan = base.media(fps=24, edges=edges, path=['A', 'B'], check_players=True)
        other = base.media(fps=24, edges=edges, path=['A', 'D'], check_players=True)
        score = _score((60, 4), (60, 4), (None, 4), (60, 5), (None, 3))
        crossing = _score((60, 4), (60, 5), (None, 3), (60, 5), (None, 3))
        good, changed, bad = self.check_tampering('path_boundary', plan, score, ['I'] * 5, other, crossing)
        self.assertEqual(good['count'], 2)
        for check, section in ((changed, 'D'), (bad, 'B')):
            failure, = [item for item in check['instances'] if not item['valid']]
            self.assertEqual((failure['index'], failure['section']), (1, section))

    def test_breath_budget_across_reverse_order_seam(self):
        base = _single_part('AB', 8, 'flute')
        plan = base.media(fps=24, edges=[('B', 'A')], path=['B', 'A'], check_players=True)
        score = _score((60, 5), (None, 4), (60, 7))
        longer = _score((60, 6), (None, 3), (60, 7))
        checks = self.check_tampering('path_breath', plan, score, ['I', 'I'], plan.tempo(59), longer)
        for check, seconds in zip(checks, ([12, 1], [720, 59], [13, 1]), strict=True):
            last = check['instances'][-1]
            self.assertEqual((last['limit'], last['seconds']), (12, seconds))

    def test_change_time_on_return_after_tempo_change(self):
        cases = path_audit_cases()
        plan, score, harmony = cases['boundary']
        earlier = deepcopy(score)
        earlier['voices'][0][0]['duration'] = [1, 2]
        earlier['voices'][0][2]['duration'] = [5, 2]
        checks = self.check_tampering('path_instrument_change', _free_line(plan), score, harmony,
                                      _free_line(cases['short'][0]), earlier)
        for check, available, required in zip(checks, (1500, 1500, 1000), (1500, 1501, 1500), strict=True):
            outward, returning = check['instances'][0]['changes']
            self.assertIs(outward['valid'], True)
            self.assertEqual((returning['available_ms'], returning['required_ms']), ([available, 1], required))
            if not check['truth']:
                self.assertEqual(returning['steps'], [dict(index=1, section='B'), dict(index=2, section='A')])

    def test_workload_counts_the_repeated_part_twice(self):
        plan, score, harmony = path_audit_cases()['boundary']
        base = _free_line(plan)
        limit = base.workload(player='P', window_ms=12000, max_active_ms=2500)
        lower = base.workload(player='P', window_ms=12000, max_active_ms=2499)
        longer = deepcopy(score)
        longer['voices'][0][1]['duration'] = [2, 1]
        longer['voices'][0][2]['duration'] = [1, 1]
        checks = self.check_tampering('path_workload', limit, score, harmony, lower, longer)
        self.assertEqual([row['instances'][0]['active_ms'] for row in checks], [[2500, 1], [2500, 1], [4500, 1]])

    def test_no_change_on_route_with_one_instrument(self):
        plan, score, harmony = path_audit_cases()['boundary']
        selected = _free_line(plan).media(fps=24, edges=[('A', 'A')], path=['A', 'A'], check_players=True)
        report = rule_matrix(selected, score, harmony)
        self.assertEqual(report['compliance'], 'incomplete')
        self.check_missing(report, 'path_instrument_change')
        self.assertIs(report['rows']['instrument_change']['checks'][0]['truth'], True)

    def test_no_applicable_events_on_silent_route(self):
        base = _single_part('AB', 4, 'flute')
        plan = base.media(fps=24, edges=[('A', 'A')], path=['A', 'A'], check_players=True)
        score = _score((None, 4), (60, 4))
        loaded = plan.workload(player='P', window_ms=12000, max_active_ms=8000)
        for target in (plan, loaded):
            report = rule_matrix(target, score, ['I', 'I'])
            self.assertEqual(report['compliance'], 'incomplete')
            for kind in ('path_boundary', 'path_breath', 'path_playability', 'path_workload'):
                if target is plan and kind == 'path_workload':
                    continue
                with self.subTest(kind=kind, workload=target is loaded):
                    self.check_missing(report, kind)

    def test_no_orphan_breath_declaration_for_strings(self):
        plan = _single_part('A', 4, 'violin').workload(player='P', window_ms=12000, max_active_ms=8000)
        plan = plan.media(fps=24, edges=[('A', 'A')], path=['A', 'A'], check_players=True)
        report = rule_matrix(plan, _score((60, 4)), ['I'])
        breath = report['rows']['path_breath']
        self.assertEqual((breath['program'], breath['checks']), ('not_applicable', []))
        self.assertEqual((breath['declaration'], breath['audit']), ('path_breath_checked', report['audit']))
        self.assertIn('score', breath['scope'])
        self.assertNotIn('path_breath_checked', report['unlinked_declarations'])
        self.assertEqual(report['missing'], [])
        self.assertEqual(report['compliance'], 'passed')
        self.assertIs(self.check_row(report, 'path_workload')['truth'], True)


if __name__ == '__main__':
    unittest.main()
