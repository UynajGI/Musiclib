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
