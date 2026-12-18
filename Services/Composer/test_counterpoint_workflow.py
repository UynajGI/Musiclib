from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples import composer_counterpoint as counterpoint
from Services.Composer import Plan, current, read_project, recheck, solve, verify_plan, windows


class CounterpointWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with TemporaryDirectory() as folder:
            subprocess.run([sys.executable, '-m', 'examples.composer_counterpoint', '17', Path(folder) / 'counterpoint.json'],
                           cwd=Path(counterpoint.__file__).resolve().parents[1], check=True)
            cls.projects = {'empty': read_project(Path(folder) / 'counterpoint.empty.json'),
                            'completion': read_project(Path(folder) / 'counterpoint.json')}

    def test_empty_canon_and_search_constraints(self):
        version = current(self.projects['empty'])
        generator = version['spec']['generator']
        plan = generator['plan']
        self.assertFalse(plan['locks'])
        self.assertTrue(all('pitch' not in event for line in plan['lines'].values() for event in line))
        self.assertTrue(plan['polyphony'])
        cuts = {row['rule'] for row in generator['record']['deletions'] if row['removed']}
        self.assertTrue({'motive', 'suspension', 'resolve'} <= cuts)
        frames = windows(version['score'])
        self.assertEqual([row['start'] for row in frames], [[t, 1] for t in (0, 2, 4, 5, 6, 7, 8, 9, 10, 11)])
        self.assertEqual([row['pairs'] for row in frames], [[], []] + [[[0, 1]]] * 8)
        notes = {row['start'][0]: row['active'] for row in frames}
        for t in (0, 2, 4, 5, 7):
            self.assertEqual(notes[t][0]['key'] - notes[t + 4][1]['key'], 12)
        self.assertEqual(notes[5][0]['id'], notes[6][0]['id'])
        self.assertEqual(notes[6][1]['id'], notes[7][1]['id'])
        self.assertIn(notes[5][0]['key'] - notes[5][1]['key'], (7, 8, 9, 12, 15, 16, 19))
        self.assertEqual(notes[6][0]['key'] - notes[6][1]['key'], 17)
        self.assertIn(notes[7][0]['key'] - notes[7][1]['key'], (15, 16))

    def test_fixed_answer_and_pitch_only_revision_after_reload(self):
        counterpoint.check_projects(self.projects, (52, 50, 52, 55, 53))
        parent, child = self.projects['completion']['versions']
        before, after = (v['spec']['generator'] for v in (parent, child))
        self.assertEqual(before['plan']['locks'], {'answer': ['duration', 'onset', 'pitch', 'rest']})
        self.assertEqual(after['plan']['edit']['parent'], before['identity'])
        self.assertEqual(child['parent'], parent['version_id'])
        self.assertEqual(after['plan']['edit']['score'], parent['score'])
        self.assertEqual(after['plan']['edit']['windows'], [dict(part='lead', start=[8, 1], end=[10, 1], fields=['pitch'])])
        cuts = {row['rule'] for row in after['record']['deletions'] if row['removed']}
        self.assertTrue({'edit_lock', 'new_pitch'} <= cuts)
        self.assertIn('poly_0_1', {row['rule'] for row in before['record']['deletions'] if row['removed']})
        expected = deepcopy(parent['score'])
        replacement = child['score']['voices'][0][5]['pitch']
        self.assertNotEqual(expected['voices'][0][5]['pitch'], replacement)
        expected['voices'][0][5]['pitch'] = replacement
        self.assertEqual(child['score'], expected)

    def test_another_answer_and_impossible_resolution(self):
        other = (50, 48, 50, 53, 52)
        projects = counterpoint.run(22, answer=other)
        version = current(projects['completion'])
        self.assertEqual(counterpoint.check_score(version), other)
        self.assertEqual([w['active'][0]['key'] for w in windows(version['score'])[:6]], [62, 60, 62, 65, 65, 64])
        impossible = counterpoint.composition((50, 48, 50, 53, 55))
        result = solve(impossible, seed=22)
        self.assertEqual((result.record['status'], result.record['stop']), ('infeasible_in_domain', 'exhausted'))
        self.assertIn('resolve', {d['rule'] for d in result.record['deletions']})
        self.assertFalse(result.feasible)

    def test_no_local_alternative_preserves_parent(self):
        plan = counterpoint.composition((53, 52, 53, 57, 55))
        selected = counterpoint.choose(plan, 17)
        project = selected.commit()
        original = deepcopy(project)
        result = solve(counterpoint.variation(selected), seed=17)
        self.assertFalse(result.feasible)
        self.assertEqual((result.record['status'], result.record['stop']), ('infeasible_in_domain', 'exhausted'))
        self.assertEqual(project, original)

    def test_reject_reattack_rest_early_entry_and_wrong_resolution(self):
        version = current(self.projects['completion'])
        generator = version['spec']['generator']
        plan = Plan.restore(generator['plan'])
        for case in ('preparation', 'reattack', 'rest', 'entry', 'resolution'):
            with self.subTest(case=case):
                score = deepcopy(version['score'])
                lead, answer = score['voices']
                if case == 'preparation':
                    answer[1]['pitch'] = answer[2]['pitch']
                elif case == 'reattack':
                    lead[3:4] = [dict(lead[3], duration=[1, 1]), dict(lead[3], duration=[1, 1], id='reattack')]
                elif case == 'rest':
                    lead[4]['pitch'] = None
                elif case == 'entry':
                    answer[0]['pitch'] = answer[1]['pitch']
                else:
                    lead[4]['pitch'] = lead[3]['pitch']
                report = verify_plan(plan, score, generator['harmony'])
                self.assertIn('poly_0_1', {v['kind'] for v in report['violations']})
                self.assertEqual(recheck(plan, score, generator['harmony'])['report'], report)
