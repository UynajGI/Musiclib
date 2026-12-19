from copy import deepcopy
import unittest

from Services.Composer import Note, Plan, build_score, solve
from Services.Composer.test_path_proof import _plan as switch_plan
from Services.Composer.test_string_fingering import VIOLIN, plan_for
from Services.Composer.test_upgrade import window_audit_cases
from examples.matrix_audit import checked_matrix as rule_matrix


def _switch(delay):
    data = switch_plan(delay, enabled=False).data
    data['lines'] = {}
    del data['media']
    return Plan.restore(data)


class EnsembleMatrix(unittest.TestCase):
    def check_tampering(self, kind, declaration, plan, score, harmony, changed_plan, changed_score):
        original = rule_matrix(plan, score, harmony)
        parameter = rule_matrix(changed_plan, score, harmony)
        edited = rule_matrix(plan, changed_score, harmony)
        self.assertNotEqual(parameter['plan_sha256'], original['plan_sha256'])
        self.assertEqual(parameter['score_sha256'], original['score_sha256'])
        self.assertEqual(edited['plan_sha256'], original['plan_sha256'])
        self.assertNotEqual(edited['score_sha256'], original['score_sha256'])
        checks = []
        for report, valid in ((original, True), (parameter, False), (edited, False)):
            row = report['rows'][kind]
            self.assertEqual((row['support'], row['program']), ('certificate', 'evaluated'))
            check = row['checks'][0]
            self.assertIs(check['truth'], valid)
            self.assertEqual(check['violations'], int(not valid))
            self.assertGreater(check['count'], 0)
            self.assertEqual(check['count'], len(check['instances']))
            self.assertEqual(check['cost'], [0, 1])
            if valid or kind != 'string_fingering':
                self.assertEqual((check['declaration'], check['audit']), (declaration, report['audit']))
            else:
                self.assertEqual((check['declaration'], check['audit']), (None, 'missing'))
                self.assertIn(dict(rule='fingering:P', reason='infeasible_in_domain'), report['missing'])
            self.assertEqual(report['compliance'], ('incomplete' if kind == 'lyric_onsets' else 'passed')
                             if valid else 'failed')
            for other in row['checks'][1:]:
                self.assertIs(other['truth'], True)
            checks.append(check)
        return checks

    def test_polyphony_passing_note_and_meter_accent(self):
        def counterpoint(meter):
            return Plan(key='C major', meter=meter, sections=[('A', 1)],
                        parts={'x': (60, 64), 'y': (48, 50)}).polyphony()

        plan = counterpoint((4, 4))
        bass = [dict(pitch=48, duration=[4, 1])]
        score = build_score([[60, 62, dict(pitch=64, duration=[2, 1])], bass])
        unresolved = build_score([[60, 62, dict(pitch=62, duration=[2, 1])], bass])
        good, meter, bad = self.check_tampering('polyphony', 'poly_0_1_checked', plan, score, ['I'],
                                                counterpoint((8, 8)), unresolved)
        self.assertEqual(good['instances'], meter['instances'])
        self.assertEqual([w['start'] for w in good['instances']], [[0, 1], [1, 1], [2, 1]])
        self.assertEqual(bad['instances'][-1]['notes'][0]['key'], 62)
        parallel = build_score([[60, 62, None, None], [48, 50, None, None]])
        check, = rule_matrix(plan, parallel, ['I'])['rows']['polyphony']['checks']
        self.assertEqual((check['truth'], check['violations'], check['count']), (False, 1, 2))
        separate = build_score([[60, 62, None, None], [None, None, 48, 48]])
        report = rule_matrix(plan, separate, ['I'])
        check, = report['rows']['polyphony']['checks']
        self.assertEqual((check['count'], check['truth'], check['cost']), (0, None, None))
        self.assertIn(dict(rule='poly_0_1', reason='no_applicable_events'), report['missing'])
        self.assertEqual(report['compliance'], 'incomplete')

    def test_player_range_and_activity(self):
        cases = window_audit_cases()
        plan, score, harmony = cases['players']
        custom = dict(plan.data['ensemble']['x']['model'], range=[61, 93])
        narrow = plan.ensemble({'x': 'custom', 'y': 'violin'}, registry={'custom': custom})
        good, changed, bad = self.check_tampering('active_and_in_range', 'player_0_checked', plan, score, harmony,
                                                   narrow, cases['range_bad'][1])
        self.assertEqual(good['instances'], changed['instances'])
        self.assertEqual((good['instances'][0]['key'], bad['instances'][0]['key']), (60, 59))
        silent = rule_matrix(*cases['inactive_bad'])['rows']['active_and_in_range']['checks'][0]
        self.assertIs(silent['truth'], False)
        self.assertEqual([event['key'] for event in silent['instances']], [None, None])

    def test_chair_range_endpoints_and_empty_desk(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (40, 100)})
        violin = plan.orchestrate({'x': 'violin'})
        score = build_score([[55, 96]])
        self.check_tampering('chair', 'chair_0_checked', violin, score, ['I'],
                             plan.orchestrate({'x': 'viola'}), build_score([[55, 97]]))
        report = rule_matrix(violin, score, ['I'])
        self.assertIn('score', report['rows']['chair']['scope'])
        self.assertNotIn(dict(scope='score', name='Instruments.Chair.valid:x'), report['unlinked_scope'])
        for notes in ([54, 96], [None, None]):
            with self.subTest(notes=notes):
                row, = rule_matrix(violin, build_score([notes]), ['I'])['rows']['chair']['checks']
                self.assertEqual((row['truth'], row['violations']), (False, 1))

    def test_lyrics_require_attacks_not_sustained_notes_or_rests(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'song': (60, 72)})
        plan = plan.lyrics('song', [(0, '晨'), (1, '光')])
        candidate, = solve(plan.line('song', [Note(60), Note(62)]), max_solutions=1).candidates
        score = candidate.score
        rest = deepcopy(score)
        rest['voices'][0][1]['pitch'] = None
        earlier = plan.lyrics('song', [(0, '晨'), ('1/2', '光')])
        good, changed, bad = self.check_tampering('lyric_onsets', 'lyric_onsets_0_checked', plan, score,
                                                  candidate.harmony, earlier, rest)
        ids = [event['id'] for event in score['voices'][0]]
        self.assertEqual(good['instances'][0]['events'], ids)
        for check in (changed, bad):
            self.assertEqual(check['instances'][0]['events'], [ids[0], None])
        wrong_text = deepcopy(score)
        wrong_text['voices'][0][1]['source']['syllable'] = '雨'
        rows = rule_matrix(plan, wrong_text, candidate.harmony)['rows']
        self.assertIs(rows['lyric_onsets']['checks'][0]['truth'], True)
        self.assertIs(rows['lyric_text']['checks'][0]['truth'], False)

    def test_fingering_shift_limit_unplayable_pitch_and_missing_witness(self):
        base = plan_for('violin', 'x').tempo(60).perform(seed=3, tempi=[(2, 120)])
        plan = base.fingering(**VIOLIN)
        score = build_score([[57, None, None, 61]])
        short = base.fingering(**dict(VIOLIN, shift_ms=1501))
        good, changed, bad = self.check_tampering('string_fingering', 'fingering_0_checked', plan, score, ['I'],
                                                  short, build_score([[57, None, None, 59]]))
        shift, = good['instances'][0]['shifts']
        self.assertEqual((shift['available_ms'], shift['required_ms']), ([1500, 1], 1500))
        self.assertEqual(changed['instances'][0]['conflict']['kind'], 'shift_time')
        self.assertEqual(bad['instances'][0]['conflict']['kind'], 'unplayable_pitch')
        limited = base.fingering(**dict(VIOLIN, max_nodes=1))
        report = rule_matrix(limited, score, ['I'])
        row, = report['rows']['string_fingering']['checks']
        self.assertEqual((row['truth'], row['violations'], row['declaration']), (None, 0, None))
        self.assertIn(dict(rule='fingering:P', reason='budget_exhausted'), report['missing'])
        self.assertEqual(report['rows']['string_fingering']['program'], 'incomplete')

    def test_workload_uses_the_union_across_the_tempo_change(self):
        base = Plan(key='C major', meter=(6, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (64, 64)})
        piano = dict(player='K', instrument='piano', hand='right')
        base = base.tempo(60).perform(seed=2, tempi=[(2, 120)]).ensemble({'x': piano, 'y': piano})
        plan = base.workload(player='K', window_ms=3000, max_active_ms=2500)
        limit = base.workload(player='K', window_ms=3000, max_active_ms=2499)
        x = [60, 60, None, None, None, None]
        score = build_score([x, [None, 64, None, 64, 64, None]])
        extra = build_score([x, [None, 64, 64, 64, 64, None]])
        good, changed, bad = self.check_tampering('workload', 'workload_0_checked', plan, score, ['I'], limit, extra)
        load, = good['instances']
        self.assertEqual((load['start_ms'], load['stop_ms']), ([500, 1], [3500, 1]))
        self.assertEqual([c['instances'][0]['active_ms'] for c in (good, changed, bad)],
                         [[2500, 1], [2500, 1], [3000, 1]])

    def test_instrument_change_uses_the_performance_clock(self):
        candidate, = solve(switch_plan(3000, enabled=False), max_solutions=1).candidates
        score = candidate.score
        longer = deepcopy(score)
        longer['voices'][0][1]['duration'] = [2, 1]
        longer['voices'][0][2]['duration'] = [1, 1]
        checks = self.check_tampering('instrument_change', 'switch_0_1_checked', _switch(3000), score,
                                      candidate.harmony, _switch(3001), longer)
        for check, available, required in zip(checks, (3000, 3000, 2000), (3000, 3001, 3000), strict=True):
            change, = check['instances'][0]['changes']
            self.assertEqual((change['available_ms'], change['required_ms']), ([available, 1], required))
            self.assertIs(change['valid'], check['truth'])

    def test_only_adjacent_instruments_have_change_events(self):
        plan = Plan(key='C major', meter=(6, 4), sections=[('A', 1)], parts={p: (60, 70) for p in 'xyz'})
        plan = plan.tempo(60).ensemble({'x': dict(player='P', instrument='flute', change_ms=1000),
                                        'y': dict(player='P', instrument='clarinet_bb'),
                                        'z': dict(player='P', instrument='violin')})
        score = build_score([[60, None, None, None, None, None], [None, None, 62, None, None, None],
                             [None, None, None, None, 64, None]])
        report = rule_matrix(plan, score, ['I'])
        checks = {row['rule']['id']: row for row in report['rows']['instrument_change']['checks']}
        absent = checks['switch_0_2']
        self.assertEqual(absent['count'], 0)
        self.assertIsNone(absent['truth'])
        self.assertIsNone(absent['cost'])
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertEqual(absent['instances'], [])
        self.assertIn(dict(rule='switch_0_2', reason='no_applicable_events'), report['missing'])
        for name, source, target in [('switch_0_1', 'x', 'y'), ('switch_1_2', 'y', 'z')]:
            self.assertIs(checks[name]['truth'], True)
            change, = checks[name]['instances'][0]['changes']
            self.assertEqual((change['from_part'], change['to_part'], change['available_ms']),
                             (source, target, [1000, 1]))

    def test_all_rests_remove_attacks_and_leave_zero_workload(self):
        plan = plan_for('violin', 'x').fingering(**VIOLIN).lyrics('x', [(0, '晨')])
        plan = plan.workload(player='P', window_ms=1500, max_active_ms=1000)
        report = rule_matrix(plan, build_score([[None] * 4]), ['I'])
        rows = report['rows']
        self.assertEqual(report['compliance'], 'failed')
        self.assertIs(rows['active_and_in_range']['checks'][0]['truth'], False)
        lyrics, = rows['lyric_onsets']['checks']
        self.assertIs(lyrics['truth'], False)
        self.assertEqual(lyrics['instances'][0]['events'], [None])
        fingering, = rows['string_fingering']['checks']
        self.assertIs(fingering['truth'], False)
        self.assertEqual(fingering['instances'][0]['conflict']['kind'], 'player_inactive')
        workload, = rows['workload']['checks']
        self.assertEqual(workload['instances'][0]['active_ms'], [0, 1])

    def test_unconfigured_rules_have_no_result(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 72)})
        rows = rule_matrix(plan, build_score([[60, 62]]), ['I'])['rows']
        for kind in ('polyphony', 'active_and_in_range', 'chair', 'lyric_onsets', 'string_fingering',
                     'workload', 'instrument_change'):
            with self.subTest(kind=kind):
                self.assertEqual(rows[kind]['checks'], [])
                self.assertEqual((rows[kind]['program'], rows[kind]['audit']), ('not_reported', 'not_reported'))


if __name__ == '__main__':
    unittest.main()
