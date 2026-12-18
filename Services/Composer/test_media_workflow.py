from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples import composer_media as media
from Services.Composer import (Plan, current, read_project, recheck, solve, verify_plan,
                               write_project)


class MediaWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.project = media.run(17)

    def test_midi_route_clock_and_cues(self):
        from io import BytesIO
        import mido
        from Services.Composer import performance_midi
        original = deepcopy(self.project)
        for version, seconds, marks in zip(self.project['versions'], (11.5, 11), ([192], [144, 192]), strict=True):
            linear, _ = performance_midi(version)
            payload, report = performance_midi(version, follow_path=True)
            self.assertAlmostEqual(mido.MidiFile(file=BytesIO(linear)).length, 9)
            midi = mido.MidiFile(file=BytesIO(payload))
            self.assertAlmostEqual(midi.length, seconds)
            self.assertEqual([cue['frame'] for cue in report['path_cues']], [[n, 1] for n in marks for _ in range(2)])
            for track, part in zip(midi.tracks[1:], media.PARTS, strict=True):
                tick = 0
                attacks = []
                for event in track:
                    tick += event.time
                    if event.type == 'note_on':
                        attacks.append(tick)
                self.assertEqual(tick, report['end_tick'])
                for cue in report['path_cues']:
                    if cue['part'] == part:
                        self.assertIn(cue['tick'], attacks)
        self.assertEqual(self.project, original)

    def test_return_to_slower_section_and_pedal(self):
        from io import BytesIO
        import mido
        from Services.Composer import Note, performance_midi
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 60)})
        plan = plan.line('x', [Note(60)] * 4).tempo(60).ensemble({'x': dict(instrument='piano', player='P', hand='right')})
        plan = plan.perform(seed=0, tempi=[(1, 120)], sustain={'P': [(1, 3)]})
        for path in ([], ['B', 'A', 'B']):
            result = solve(plan.media(fps=24, edges=[('B', 'A'), ('A', 'B')], path=path))
            version = current(result.select(result.candidates[0]).commit())
            if not path:
                with self.assertRaisesRegex(ValueError, 'nonempty media path'):
                    performance_midi(version, follow_path=True)
                continue
            payload, report = performance_midi(version, follow_path=True)
            midi = mido.MidiFile(file=BytesIO(payload))
            self.assertAlmostEqual(midi.length, 3.5)
            self.assertEqual([m.tempo for m in midi.tracks[0] if m.type == 'set_tempo'], [500000, 1000000, 500000])
            self.assertEqual(report['tracks'][0]['pedal_intervals'], 3)
            self.assertEqual([m.value for m in midi.tracks[1] if m.type == 'control_change'], [127, 0] * 3)

    def test_path_breath_and_workload_change_rhythm_choice(self):
        from Services.Composer import Note, Rest
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        base = base.tempo(60).perform(seed=1).ensemble({'x': dict(instrument='flute', player='P')})
        base = base.rhythm('x', [[Note(60, 4)], [Note(60), Rest(2), Note(60)]])
        settings = dict(fps=24, edges=[('A', 'A')], path=['A'] * 4)
        source = solve(base.media(**settings), max_solutions=None)
        self.assertEqual(len(source.candidates), 2)
        held = next(c for c in source.candidates if len(c.score['voices'][0]) == 1)
        for limit, violation in ((None, 'path_breath'), (5000, 'path_workload')):
            plan = base.media(**settings, check_players=True)
            if limit:
                plan = plan.workload(player='P', window_ms=8000, max_active_ms=limit)
            result = solve(plan, max_solutions=None)
            picked, = result.candidates
            paused = solve(plan, max_nodes=2, max_solutions=None, save_state=True)
            state = json.loads(json.dumps(paused.checkpoint, sort_keys=True))
            self.assertTrue(state['record']['path_conflicts'])
            resumed = solve(plan, resume=state, max_solutions=None)
            self.assertEqual(resumed.record['path_conflicts'], result.record['path_conflicts'])
            self.assertEqual(resumed.candidates[0].score, picked.score)
            project = resumed.select(resumed.candidates[0]).commit()
            with TemporaryDirectory() as folder:
                path = Path(folder) / 'loop.json'
                write_project(project, path)
                frozen = current(read_project(path))['spec']['generator']
            self.assertEqual(frozen['record']['path_conflicts'], result.record['path_conflicts'])
            self.assertEqual(len(picked.score['voices'][0]), 3)
            self.assertTrue(all(row['valid'] for row in picked.evidence['media']['players']))
            report = verify_plan(plan, held.score, held.harmony)
            self.assertIn(violation + ':P', [row['kind'] for row in report['violations']])
            self.assertTrue(any(row['kind'] == violation and not row['valid'] for row in report['media']['players']))

    def test_path_change_time(self):
        from Services.Composer import Note, Rest
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 60), 'y': (62, 62)})
        base = base.tempo(60).perform(seed=1, tempi=[(4, 120)])
        base = base.line('x', [Rest(), Note(60), Rest(6)]).line('y', [Rest(6), Note(62), Rest()])
        base = base.ensemble({'x': dict(instrument='flute', player='P', change_ms=1600),
                              'y': dict(instrument='clarinet_bb', player='P')})
        settings = dict(fps=24, edges=[('B', 'A')], path=['B', 'A'])
        from Services.Composer import evidence_coverage, performance_midi
        result = solve(base.media(**settings))
        candidate = result.candidates[0]
        _, playback = performance_midi(current(result.select(candidate).commit()), follow_path=True)
        self.assertEqual(playback['end_tick'], 8 * playback['ppqn'])
        plan = base.media(**settings, check_players=True)
        coverage = evidence_coverage(plan, candidate.score, candidate.harmony)
        check, = [row for row in coverage['rules'] if row['rule']['id'] == 'path_playability']
        self.assertFalse(check['truth'])
        self.assertEqual(check['violations'], 1)
        report = verify_plan(plan, candidate.score, candidate.harmony)
        change, = [row for row in report['media']['players'] if row['kind'] == 'path_instrument_change']
        self.assertEqual(change['steps'], [dict(index=0, section='B'), dict(index=1, section='A')])
        self.assertEqual(change['window_seconds'], [[3, 2], [3, 1]])
        for propagate in (False, True):
            result = solve(plan, propagate=propagate)
            self.assertFalse(result.feasible)
            conflict, = result.record['path_conflicts']
            self.assertEqual(conflict['violations'], [change])
            self.assertTrue(conflict['rhythm'])
        self.assertEqual((change['available_ms'], change['required_ms'], change['valid']), ([1500, 1], 1600, False))
        with self.assertRaisesRegex(ValueError, 'media path'):
            base.media(fps=24, edges=[('B', 'A')], check_players=True)

    def test_local_edit_and_clock_after_reload(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'media.json'
            write_project(self.project, path)
            project = read_project(path)
        before, after = media.check_project(project)
        self.assertEqual(before, dict(frame=132, route=list(media.ORIGINAL_ROUTE), duration=[23, 2],
                                      seam_gaps_ms=[0] * 8))
        self.assertEqual(after, dict(frame=144, route=list(media.ROUTE), duration=[11, 1],
                                     seam_gaps_ms=[0] * 10))
        parent, child = project['versions']
        old, new = (v['spec']['generator'] for v in (parent, child))
        self.assertEqual(new['plan']['edit']['score'], parent['score'])
        windows = new['plan']['edit']['windows']
        self.assertEqual([(w['part'], w['start'], w['end']) for w in windows],
                         [('lead', [8, 1], [12, 1]), ('bass', [8, 1], [12, 1])])
        for line, revised, at in zip(parent['score']['voices'], child['score']['voices'], (7, 4), strict=True):
            self.assertEqual(line[:at] + line[at + 3:], revised[:at] + revised[at + 3:])
            self.assertEqual([e['duration'] for e in line[at:at + 3]], [[1, 1], [2, 1], [1, 1]])
            self.assertEqual([e['duration'] for e in revised[at:at + 3]], [[2, 1], [1, 1], [1, 1]])
        for frozen, frame, loop in ((old, 132, 'explore'), (new, 144, 'action')):
            report = frozen['evidence']
            marks = report['media']['cues']
            self.assertEqual([mark['actual'] for mark in marks], [[frame, 1]] * 2)
            clock = {row['id']: row for row in report['performance']}
            self.assertEqual([Fraction(*clock[m['event']]['start']) for m in marks], [Fraction(frame, 24)] * 2)
            edges = {(e['source'], e['target']) for e in report['media']['edges'] if e['valid']}
            self.assertEqual({a for a, b in edges if a == b}, {loop})
            route = frozen['plan']['media']['path']
            self.assertTrue(set(zip(route, route[1:])) <= edges)
            self.assertTrue(report['returns'][0]['valid'])
        self.assertEqual([step['start'] for step in new['evidence']['media']['path']],
                         [[0, 1], [5, 2], [5, 1], [7, 1], [9, 1]])

    def test_cli_alternate_theme_fractional_beat_and_return_path(self):
        route = ['theme', 'explore', 'action', 'explore', 'action', 'theme.2']
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'game.json'
            process = subprocess.run([sys.executable, '-B', '-m', 'examples.composer_media', '23', str(path),
                                      '--theme', '67', '69', '72', '67', '--frame', '139', '--route', *route],
                                     cwd=Path(__file__).resolve().parents[2], check=True, capture_output=True, text=True)
            project = read_project(path)
        self.assertEqual(json.loads(process.stdout), media.check_project(project))
        for version in project['versions']:
            lead = version['score']['voices'][0]
            for phrase in (lead[:4], lead[-4:]):
                self.assertEqual([(e['pitch']['letter'], e['pitch']['octave']) for e in phrase],
                                 [('G', 4), ('A', 4), ('C', 5), ('G', 4)])
        result = current(project)['spec']['generator']['evidence']['media']
        self.assertEqual([row['section'] for row in result['path']], route)
        self.assertEqual(result['duration'], [27, 2])
        self.assertEqual([mark['beat'] for mark in result['cues']], [[115, 12]] * 2)
        self.assertEqual([mark['actual'] for mark in result['cues']], [[139, 1]] * 2)

    def test_reject_forbidden_route_and_wrong_frame_without_commit(self):
        selected = media.choose(media.composition(17, media.THEME), 17)
        project = selected.commit()
        original = deepcopy(project)
        with self.assertRaisesRegex(ValueError, 'undeclared transition'):
            media.redirect(selected, 144, media.ORIGINAL_ROUTE)
        with self.assertRaisesRegex(ValueError, 'new action frame'):
            media.redirect(selected, 156, media.ROUTE)
        edit = media.redirect(selected, 144, media.ROUTE)
        wrong = edit.media(fps=24, cues=[('lead', 10, 145, 0)], edges=edit.data['media']['edges'], path=media.ROUTE)
        result = solve(wrong, seed=17)
        self.assertFalse(result.feasible)
        self.assertEqual(result.record['status'], 'infeasible_in_domain')
        self.assertEqual(project, original)

    def test_detect_cue_loop_theme_and_locked_event_tampering(self):
        version = current(self.project)
        frozen = version['spec']['generator']
        plan = Plan.restore(frozen['plan'])
        for problem in ('attack', 'loop', 'return', 'edit_identity'):
            with self.subTest(problem=problem):
                score = deepcopy(version['score'])
                lead = score['voices'][0]
                if problem == 'attack':
                    lead[7]['duration'], lead[8]['duration'] = [1, 1], [2, 1]
                elif problem == 'loop':
                    lead[9]['pitch']['alter'] += 1
                elif problem == 'return':
                    lead[-2]['pitch']['alter'] += 1
                else:
                    lead[5]['id'] = 'changed-exploration'
                report = verify_plan(plan, score, frozen['harmony'])
                self.assertEqual(report['status'], 'failed')
                self.assertEqual(recheck(plan, score, frozen['harmony'])['report'], report)
                if problem == 'attack':
                    self.assertFalse(report['media']['cues'][0]['valid'])
                    self.assertTrue(report['media']['cues'][1]['valid'])
                elif problem == 'loop':
                    loop, = [edge for edge in report['media']['edges'] if edge['source'] == edge['target']]
                    self.assertFalse(loop['valid'])
                else:
                    self.assertIn(problem, {item['kind'] for item in report['violations']})


if __name__ == '__main__':
    unittest.main()
