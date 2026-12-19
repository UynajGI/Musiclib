from copy import deepcopy
from hashlib import sha256
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, audit_generator, check_coverage, composer as c,
                               evidence_coverage, generator_certificate, solve, verify_plan)
from Services.Composer.generator_proof import _certificate, replay_generator


def _plan(delay, *, path=('A', 'B', 'A'), enabled=True):
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)],
                parts={'x': (60, 60), 'y': (62, 62)})
    plan = plan.tempo(60).perform(seed=1, tempi=[(4, 120)])
    plan = plan.line('x', [Rest(), Note(60), Rest(2), Rest(4)])
    plan = plan.line('y', [Rest(4), Rest(2), Note(62), Rest()])
    plan = plan.ensemble({'x': dict(instrument='flute', player='P', change_ms=delay),
                          'y': dict(instrument='clarinet_bb', player='P')})
    return plan.media(fps=24, edges=[('A', 'B'), ('B', 'A')], path=path, check_players=enabled)


def path_audit_cases():
    plan = _plan(1500)
    picked, = solve(plan).candidates
    return {'boundary': (plan, picked.score, picked.harmony),
            'short': (_plan(1501), picked.score, picked.harmony),
            'forward': (_plan(1501, path=('A', 'B')), picked.score, picked.harmony)}


class PathProof(unittest.TestCase):
    def test_breath_limit_and_rest_on_repeated_route(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        base = base.tempo(60).perform(seed=1).ensemble({'x': dict(instrument='flute', player='P')})
        for steps, notes, peak in [(3, [Note(60, 4)], 12), (4, [Note(60, 4)], 16),
                                   (4, [Note(60), Rest(2), Note(60)], 2)]:
            with self.subTest(steps=steps, peak=peak), TemporaryDirectory() as tmp:
                source = base.line('x', notes)
                candidate, = solve(source).candidates
                plan = source.media(fps=24, edges=[('A', 'A')], path=['A'] * steps, check_players=True)
                args = plan, candidate.score, candidate.harmony
                self.assertEqual(solve(plan).feasible, peak <= 12)
                audit = None
                if os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit = audit_generator(*args, Path(tmp) / 'Air.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))
                coverage = evidence_coverage(*args, audit=audit)
                rows = {r['rule']['id']: r for r in coverage['rules']}
                self.assertEqual(max(r['seconds'] for r in rows['path_breath']['instances']), [peak, 1])
                for name in ('path_breath', 'path_playability'):
                    self.assertEqual(rows[name]['truth'], peak <= 12)
                    self.assertEqual(rows[name]['declaration'], name + '_checked')
                    self.assertIn('pathPlayerAirOK', rows[name]['expression'])
                self.assertTrue(rows['path_boundary']['truth'])

    def test_repeated_section_and_tempo_change(self):
        for label, args in path_audit_cases().items():
            with self.subTest(case=label), TemporaryDirectory() as tmp:
                valid = label != 'short'
                self.assertEqual(solve(args[0]).feasible, valid)
                cert = generator_certificate(*args)
                self.assertIn('path_switch_0_1_checked', cert['expected'])
                self.assertIn('path_switch_0_1', cert['scope']['score'])
                self.assertIn('performance_clock', cert['scope']['projected'])
                self.assertIn('media_path_section_bounds', cert['scope']['projected'])
                self.assertTrue({'path_boundary','path_breath','path_playability'} <= set(cert['scope']['score']))
                self.assertNotIn('path_playability', cert['scope']['python_only'])
                self.assertIn('inWindow a b v', cert['source'])
                self.assertIn('pathNotes v (offset + (finish - start)) steps', cert['source'])
                audit = None
                if os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit = audit_generator(*args, Path(tmp) / f'Path{label}.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))
                coverage = evidence_coverage(*args, audit=audit)
                rows = {r['rule']['id']: r for r in coverage['rules']}
                self.assertTrue(rows['switch_0_1']['truth'])
                self.assertEqual(rows['path_playability']['declaration'], 'path_playability_checked')
                self.assertEqual(rows['path_playability']['truth'], valid)
                self.assertTrue(rows['path_breath']['truth'])
                self.assertTrue(rows['path_boundary']['truth'])
                row = rows['path_switch_0_1']
                self.assertEqual(row['rule']['kind'], 'path_instrument_change')
                self.assertEqual(row['declaration'], 'path_switch_0_1_checked')
                self.assertEqual(row['truth'], valid)
                self.assertIn('certifiedScore.voices[0] certifiedScore.voices[1]', row['expression'])
                self.assertIn(f"({row['expression']}) = {str(valid).lower()} := by decide +kernel", cert['source'])
                changes = row['instances'][0]['changes']
                expected = [[3000, 1]] if label == 'forward' else [[3000, 1], [1500, 1]]
                self.assertEqual([e['available_ms'] for e in changes], expected)
                self.assertEqual(changes[-1]['valid'], valid)
                if not valid:
                    self.assertEqual(changes[-1]['steps'], [dict(index=1, section='B'), dict(index=2, section='A')])

    def test_path_workload_unions_overlapping_parts(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (64, 64)})
        piano = dict(player='K', instrument='piano', hand='right')
        plan = plan.tempo(60).perform(seed=1, tempi=[(2, 120)])
        plan = plan.line('x', [Rest(), Note(60, 2), Rest()]).line('y', [Rest(2), Note(64), Rest()])
        plan = plan.ensemble({'x': piano, 'y': piano}).media(fps=24, edges=[('A', 'A')],
                                                            path=['A', 'A'], check_players=True)
        candidate, = solve(plan).candidates
        for limit in (2500, 2499):
            with self.subTest(limit=limit), TemporaryDirectory() as tmp:
                target = plan.workload(player='K', window_ms=4000, max_active_ms=limit)
                self.assertEqual(solve(target).feasible, limit == 2500)
                args = target, candidate.score, candidate.harmony
                proof = generator_certificate(*args)
                self.assertIn('path_workload_0_checked', proof['expected'])
                self.assertNotIn('path_workload', proof['scope']['python_only'])
                audit = None
                if os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit = audit_generator(*args, Path(tmp) / 'Load.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))
                rows = {r['rule']['id']: r for r in evidence_coverage(*args, audit=audit)['rules']}
                self.assertTrue(rows['workload:K']['truth'])
                load = rows['path_workload_0']
                self.assertEqual(load['truth'], limit == 2500)
                self.assertEqual(load['instances'][0]['active_ms'], [2500, 1])
                self.assertIn('certifiedScore.voices[1]', load['expression'])

    def test_score_and_path_are_inputs(self):
        plan, score, harmony = path_audit_cases()['boundary']
        changed = deepcopy(score)
        changed['voices'][0][0]['duration'] = [1, 2]
        changed['voices'][0][2]['duration'] = [5, 2]
        report = verify_plan(plan, changed, harmony)
        changes = [r for r in report['media']['players'] if r['kind'] == 'path_instrument_change']
        self.assertEqual(changes[-1]['available_ms'], [1000, 1])
        row, = [r for r in evidence_coverage(plan, changed, harmony)['rules']
                if r['rule']['kind'] == 'path_instrument_change']
        self.assertFalse(row['truth'])
        plain = generator_certificate(_plan(1500, enabled=False), score, harmony)
        self.assertNotIn('pathSwitchOK', plain['source'])
        self.assertIn('switch_0_1_checked', plain['expected'])

    def test_only_rests_may_cross_the_section_boundary(self):
        data = _plan(1500).media(fps=24, edges=[('B', 'A')], path=['B', 'A'], check_players=True).data
        data['lines']['x'].pop()
        data['lines']['x'][-1]['duration'] = [6, 1]
        plan = Plan.restore(data)
        picked, = solve(plan).candidates
        changed = deepcopy(picked.score)
        changed['voices'][0][1]['duration'] = [4, 1]
        changed['voices'][0][2]['duration'] = [3, 1]
        for score, valid in [(picked.score, True), (changed, False)]:
            coverage = evidence_coverage(plan, score, picked.harmony)
            row, = [r for r in coverage['rules'] if r['rule']['kind'] == 'path_instrument_change']
            self.assertEqual(row['truth'], valid)
        self.assertIn('path_boundary:P', [v['kind'] for v in coverage['violations']])

    def test_archived_source(self):
        plan = _plan(1500)
        result = solve(plan)
        picked, = result.candidates
        project = result.select(picked).commit()
        version = c.current(project)
        old = _certificate(plan, picked.score, picked.harmony, picked.evidence, None, legacy_path=True)
        source = old['source'].encode()
        self.assertEqual(sha256(source).hexdigest(), 'd5f645cffdf0196fa3104cdfd75ffc9c9ba071df2acf74289d573e6c95816aa9')
        metadata = {k: v for k, v in old.items() if k != 'source'}
        self.assertEqual(sha256(c.canonical(metadata)).hexdigest(),
                         '4589a3ca064a9167ef4d251de66e5b0b85812b3a39e40a72d3f5eace4d2bbb61')
        rules = version['spec']['generator']['record']['rules']
        summary, = [r for r in rules if r['id'] == 'path_playability']
        self.assertEqual((summary['version'], summary['lean']), (4, 'path_playability_checked'))
        pair, = [r for r in rules if r['id'] == 'path_switch_0_1']
        self.assertEqual(pair['lean'], 'path_switch_0_1_checked')
        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
            replay_generator(version, None, archived_source=source)
        historical = deepcopy(version)
        frozen = historical['spec']['generator']
        frozen['record']['rules'] = [dict(r, version=1, lean=None) if r['id'] == 'path_playability' else r
                                     for r in rules if r['id'] != 'path_switch_0_1']
        from Services.Composer.test_legacy_evidence import resign
        resign(historical)
        self.assertEqual(replay_generator(historical, None, archived_source=source), old)
        from Services.Composer import acceptance, release
        from Services.Composer.test_legacy_evidence import delivery
        modern_files = release.freeze(project)
        self.assertIn('path_switch_0_1_checked', acceptance.package_sources(project, modern_files)['generator_proof'][1])
        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
            release.replay(delivery(project, modern_files, old), None)
        historical_project = deepcopy(project)
        historical_project['versions'][-1] = historical
        historical_files = release.freeze(historical_project)
        archive = delivery(historical_project, historical_files, old)
        self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
        self.assertNotIn('path_switch_0_1_checked',
                         acceptance.package_sources(historical_project, historical_files)['generator_proof'][1])
        modern = replay_generator(version, None)
        self.assertIn('path_switch_0_1_checked', modern['expected'])
        self.assertEqual(replay_generator(version, None, archived_source=modern['source'].encode()), modern)
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            check_coverage(plan, old['source'])
        stripped = modern['source'].replace('theorem path_switch_0_1_checked', 'theorem missing_checked')
        for target in (version, historical):
            for forged in (source + b'\n', stripped.encode(), modern['source'].replace('pathNotes x', 'pathNotes y').encode()):
                with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                    replay_generator(target, None, archived_source=forged)

    def test_no_instrument_change_on_selected_path(self):
        plan = _plan(1500).media(fps=24, edges=[('A', 'A')], path=['A', 'A'], check_players=True)
        candidate, = solve(plan).candidates
        coverage = evidence_coverage(plan, candidate.score, candidate.harmony)
        switch, = [r for r in coverage['rules'] if r['rule']['id'] == 'path_switch_0_1']
        self.assertEqual((switch['instances'], switch['count'], switch['truth'], switch['cost']), ([], 0, None, None))
        self.assertIn(dict(rule='path_switch_0_1', reason='no_applicable_events'), coverage['missing'])

    def test_path_boundary_keeps_other_player_checks(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)],
                    parts={'x': (60, 60), 'y': (64, 64), 'z': (67, 67),
                           'w': (72, 72), 'v': (70, 70)})
        base = base.tempo(60).line('x', [Note(60, 5), Rest(3)])
        base = base.line('y', [Note(64, 4), Rest(4)])
        base = base.line('z', [Rest(4), Note(67, 4)])
        base = base.line('w', [Note(72), Rest(7)])
        base = base.line('v', [Rest(4), Note(70), Rest(3)])
        base = base.ensemble({'x': dict(player='P', instrument='flute'),
                              'y': dict(player='Q', instrument='piano', hand='right'),
                              'z': dict(player='Q', instrument='piano', hand='left'),
                              'w': dict(player='R', instrument='violin', change_ms=1500),
                              'v': dict(player='R', instrument='flute')})
        candidate, = solve(base).candidates
        target = base.workload(player='Q', window_ms=8000, max_active_ms=7999)
        target = target.media(fps=24, edges=[('A', 'B')], path=['A', 'B'], check_players=True)
        report = verify_plan(target, candidate.score, candidate.harmony)
        checks = report['media']['players']
        kinds = {(row['kind'], row.get('player')) for row in checks}
        self.assertIn(('path_boundary', 'P'), kinds)
        load, = [row for row in checks if row['kind'] == 'path_workload']
        self.assertEqual(load['player'], 'Q')
        self.assertFalse(load['valid'])
        change, = [row for row in checks if row['kind'] == 'path_instrument_change']
        self.assertEqual(change['player'], 'R')
        self.assertTrue(change['valid'])
        coverage = evidence_coverage(target, candidate.score, candidate.harmony)
        rows = {row['rule']['id']: row for row in coverage['rules']}
        self.assertFalse(rows['path_workload_0']['truth'])
        self.assertEqual(rows['path_workload_0']['instances'][0]['player'], 'Q')
        switch, = [row for row in rows.values() if row['rule']['kind'] == 'path_instrument_change']
        self.assertTrue(switch['truth'])
        self.assertEqual(switch['instances'][0]['changes'][0]['player'], 'R')
        self.assertFalse(rows['path_boundary']['truth'])
        self.assertFalse(rows['path_playability']['truth'])
        self.assertEqual(rows['path_playability']['declaration'], 'path_playability_checked')
        if os.environ.get('COMPOSER_LEAN_ROOT'):
            with TemporaryDirectory() as tmp:
                audit = audit_generator(target, candidate.score, candidate.harmony, Path(tmp) / 'PathBoundary.lean',
                                        Path(os.environ['COMPOSER_LEAN_ROOT']))
                checked = evidence_coverage(target, candidate.score, candidate.harmony, audit=audit)
                self.assertEqual(checked['audit'], 'external_report_checked')
                rows = {row['rule']['id']: row for row in checked['rules']}
                self.assertFalse(rows['path_workload_0']['truth'])
                switch, = [row for row in rows.values() if row['rule']['kind'] == 'path_instrument_change']
                self.assertTrue(switch['truth'])

    def test_archived_path_workloads(self):
        from Services.Composer import acceptance, release
        from Services.Composer.generator_timeline import _PATH_WORKLOAD, _PATH_WORKLOAD_V1
        from Services.Composer.test_legacy_evidence import delivery, resign

        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (64, 64)})
        plan = plan.tempo(60).line('x', [Rest(), Note(60), Rest(2)]).line('y', [Rest(2), Note(64), Rest()])
        piano = dict(player='K', instrument='piano', hand='right')
        winds = {'x': dict(player='K', instrument='flute', change_ms=0),
                 'y': dict(player='K', instrument='clarinet_bb')}
        # Source and metadata digests from fb20208 deliveries, before pathSort replaced mergeSort.
        cases = [(1, {'x': piano, 'y': piano},
                  '6503a761f21bab4bf867651f4d3e3d427d556be87a40d7e7a0c780af29154a49',
                  'f6791f65dc5231f3453b73c4a7841b43efbc09bf83b7da24d485a321db8f30d1'),
                 (2, winds,
                  'f9eb6ee1cdf4fbee0dd13b86f705cc6b3ae0fc1675874b3b481e35d73935e066',
                  '832dac483a00d7f59934f6586de6e782f1fa2013320e077417ffcb4563cad24c')]
        for previous, ensemble, source_hash, metadata_hash in cases:
            with self.subTest(version=previous):
                target = plan.ensemble(ensemble).media(fps=24, edges=[('A', 'A')], path=['A', 'A'], check_players=True)
                target = target.workload(player='K', window_ms=4000, max_active_ms=3000)
                result = solve(target)
                picked, = result.candidates
                project = result.select(picked).commit()
                version = c.current(project)
                rules = version['spec']['generator']['record']['rules']
                by_id = {r['id']: r for r in rules}
                self.assertEqual(by_id['path_playability']['version'], 4)
                self.assertEqual(by_id['path_workload_0']['lean'], 'path_workload_0_checked')
                modern = replay_generator(version, None)
                self.assertIn('path_playability_checked', modern['expected'])
                v3 = _certificate(target, picked.score, picked.harmony, picked.evidence, None,
                                  legacy_path_summary=True)
                old = deepcopy(version)
                old_summary = next(r for r in old['spec']['generator']['record']['rules'] if r['id']=='path_playability')
                old_summary.update(version=3, lean=None)
                resign(old)
                self.assertEqual(replay_generator(old, None, archived_source=v3['source'].encode()), v3)
                with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                    replay_generator(version, None, archived_source=v3['source'].encode())
                source = v3['source'].replace(_PATH_WORKLOAD, _PATH_WORKLOAD_V1).encode()
                self.assertEqual(sha256(source).hexdigest(), source_hash)
                earlier = _certificate(target, picked.score, picked.harmony, picked.evidence, None,
                                       legacy_path_workload=True)
                for archived in (source, earlier['source'].encode()):
                    with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                        replay_generator(version, None, archived_source=archived)
                for drop, downgrade in ((True, False), (False, True), (True, True)):
                    historical = deepcopy(project)
                    old_version = c.current(historical)
                    old_rules = old_version['spec']['generator']['record']['rules']
                    if drop:
                        old_rules[:] = [r for r in old_rules if r['id'] != 'path_workload_0']
                    if downgrade:
                        next(r for r in old_rules if r['id'] == 'path_playability').update(version=previous, lean=None)
                    resign(old_version)
                    if not (drop and downgrade):
                        with self.assertRaisesRegex(ValueError, 'stale generator verification'):
                            replay_generator(old_version, None, archived_source=source)
                proof = replay_generator(old_version, None, archived_source=source)
                self.assertEqual(proof['source_sha256'], c.digest(source.decode()))
                self.assertEqual(proof['expected'], v3['expected'])
                self.assertEqual(replay_generator(old_version, None, archived_source=earlier['source'].encode()), earlier)
                with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                    replay_generator(old_version, None, archived_source=source + b'\n')
                files = release.freeze(historical)
                archive = delivery(historical, files, proof)
                self.assertEqual(sha256(files['generator.json']).hexdigest(), metadata_hash)
                self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
                original, expected = acceptance.package_sources(historical, files)['generator_proof']
                self.assertIn('path_workload_0_checked', expected)
                migrated = acceptance.audit_source(original)
                self.assertIn('List.mergeSort_eq_insertionSort', migrated)
                self.assertEqual(acceptance.audit_source(modern['source']), modern['source'])
                tactic = ('by\n  unfold pathWorkloadOK\n  simp only [List.mergeSort_eq_insertionSort '
                          '(· ≤ · : Duration → Duration → Prop)]\n  decide +kernel')
                self.assertEqual(migrated.replace(tactic, 'by decide +kernel'), original)
                if root := os.environ.get('COMPOSER_LEAN_ROOT'):
                    with TemporaryDirectory() as tmp:
                        acceptance.audit(migrated, Path(tmp) / 'Historical.lean', Path(root), expected)
                with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                    release.replay(delivery(project, release.freeze(project), proof), None)

    def test_partial_rule_downgrade_is_rejected(self):
        from Services.Composer.test_legacy_evidence import resign
        result = solve(_plan(1500))
        version = c.current(result.select(result.candidates[0]).commit())
        for change in ('remove', 'summary', 'pair'):
            with self.subTest(change=change):
                forged = deepcopy(version)
                rules = forged['spec']['generator']['record']['rules']
                if change == 'remove':
                    rules[:] = [r for r in rules if r['id'] != 'path_switch_0_1']
                elif change == 'summary':
                    next(r for r in rules if r['id'] == 'path_playability')['version'] = 1
                else:
                    next(r for r in rules if r['id'] == 'path_switch_0_1')['lean'] = None
                resign(forged)
                with self.assertRaisesRegex(ValueError, 'stale generator verification'):
                    replay_generator(forged, None)
