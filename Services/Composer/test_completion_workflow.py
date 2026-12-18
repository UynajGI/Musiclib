from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples import composer_completion as completion
from Services.Composer import Note, Plan, current, read_project, solve, verify_plan


TRIADS = {'I': (0, 4, 7), 'vi': (9, 0, 4), 'ii': (2, 5, 9), 'IV': (5, 9, 0), 'V': (7, 11, 2)}


class CompletionWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            example = Path(completion.__file__).resolve()
            (root / 'examples').mkdir()
            shutil.copy(example, root / 'examples')
            command = [sys.executable, 'examples/composer_completion.py', '17', 'completion.json']
            result = subprocess.run(command, cwd=root, env=dict(os.environ, PYTHONPATH=str(example.parents[1])),
                                    capture_output=True, text=True, check=True)
            cls.summary = json.loads(result.stdout)
            cls.projects = {'melody': read_project(root / 'completion.json')}
            for name in ('empty', 'alternative', 'bass', 'chords'):
                cls.projects[name] = read_project(root / f'completion.{name}.json')

    def test_saved_scores_and_rules(self):
        self.assertEqual(self.summary, completion.check_projects(self.projects))
        for name, project in self.projects.items():
            for version in project['versions']:
                with self.subTest(entry=name, version=version['version_id']):
                    lines = completion.check_score(version)
                    chords = version['spec']['generator']['harmony']
                    self.assertEqual(chords[-2:], ['V', 'I'])
                    self.assertEqual(lines['lead'][-1][1] % 12, 0)
                    for left, right in zip(lines['lead'], lines['lead'][1:]):
                        self.assertIn(abs(right[1] - left[1]), range(1, 6))
                    for part, line in lines.items():
                        self.assertEqual(sum(duration for _, _, duration in line), 8)
                        for start, pitch, duration in line:
                            tones = TRIADS[chords[start // 2]]
                            self.assertLessEqual(start % 2 + duration, 2)
                            self.assertIn(pitch % 12, tones)
                            if part == 'bass':
                                self.assertEqual(pitch % 12, tones[0])
                                self.assertLess(pitch, lines['inner'][start // 2][1])

    def test_two_realizations_of_one_empty_plan(self):
        first, second = (current(self.projects[k]) for k in ('empty', 'alternative'))
        left, right = (v['spec']['generator'] for v in (first, second))
        self.assertEqual(left['plan'], right['plan'])
        self.assertFalse(left['plan']['lines'])
        for bar in left['plan']['rhythms']['lead']['by_bar']:
            self.assertTrue(all(note.get('pitch') is None for row in bar for note in row))
        self.assertNotEqual(left['harmony'], right['harmony'])
        lead, other = (completion.check_score(v)['lead'] for v in (first, second))
        self.assertNotEqual([t for t, _, _ in lead], [t for t, _, _ in other])
        self.assertNotEqual([p for _, p, _ in lead], [p for _, p, _ in other])

    def test_fixed_inputs_and_local_revision(self):
        for entry, parts in (('melody', ['lead']), ('bass', ['bass']), ('chords', [])):
            version = self.projects[entry]['versions'][0]
            plan = version['spec']['generator']['plan']
            self.assertEqual(list(plan['lines']), parts)
            self.assertEqual(list(plan['locks']), parts)
            self.assertEqual(any(c['kind'] == 'harmony_at' for c in plan['controls']), entry == 'chords')
        parent, child = self.projects['melody']['versions']
        self.assertEqual(child['spec']['generator']['plan']['edit']['score'], parent['score'])
        for part, old, new in zip(completion.PARTS, parent['score']['voices'], child['score']['voices'], strict=True):
            if part == 'lead':
                self.assertEqual(old, new)
                continue
            self.assertEqual(old[:1] + old[2:], new[:1] + new[2:])
            self.assertEqual(old[1]['duration'], new[1]['duration'])
            if part == 'bass':
                self.assertNotEqual(old[1]['pitch'], new[1]['pitch'])
        self.assertEqual({row[1] for row in self.summary['melody']}, {'ii', 'IV'})

    def test_substitute_inputs_change_completion(self):
        melody = (Note(69), Note(72), Note(69), Note(65), Note(62, 2), Note(60, 2))
        bass = (Note(45, 2), Note(41, 2), Note(43, 2), Note(48, 2))
        chords = ('I', 'ii', 'V', 'I')
        projects = completion.run(17, melody=melody, bass=bass, chords=chords)
        self.assertEqual(current(projects['melody'])['spec']['generator']['harmony'][0], 'vi')
        self.assertEqual(current(projects['bass'])['spec']['generator']['harmony'], ['vi', 'IV', 'V', 'I'])
        line = completion.check_score(current(projects['chords']))['bass']
        self.assertEqual([pitch % 12 for _, pitch, _ in line], [0, 2, 7, 0])

    def test_conflicting_materials(self):
        for material in (dict(melody=(Note(60), *completion.MELODY[1:])),
                         dict(bass=(Note(43, 2), *completion.BASS[1:])),
                         dict(chords=('I', 'ii', 'IV', 'I'))):
            with self.subTest(material=material):
                result = solve(completion.composition(**material), seed=17, max_solutions=1)
                self.assertFalse(result.feasible)
                self.assertEqual(result.record['status'], 'infeasible_in_domain')

    def test_outside_edit_rejected(self):
        version = current(self.projects['melody'])
        frozen = version['spec']['generator']
        score = deepcopy(version['score'])
        inner = score['voices'][1][0]
        inner['pitch'] = dict(letter='G' if inner['pitch']['letter'] != 'G' else 'C', alter=0,
                              octave=3 if inner['pitch']['letter'] != 'G' else 4)
        self.assertEqual(Fraction(*inner['duration']), 2)
        plan = Plan.restore(frozen['plan'])
        report = verify_plan(plan, score, frozen['harmony'])
        self.assertNotEqual(report['status'], 'passed')
        self.assertTrue(any('edit' in row['kind'] for row in report['violations']), report['violations'])
