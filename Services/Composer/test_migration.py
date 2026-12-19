import json
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from Services.Composer import (
    Note, Plan, build_score, current, empty_spec, read_project, restore_selection,
    rewrite, solve, verify, verify_plan, write_project,
)
from Services.Composer.composer import migration


class ProjectMigration(unittest.TestCase):
    def run_python(self, *args):
        result = subprocess.run([sys.executable, *args], cwd=Path(__file__).resolve().parents[2],
                                capture_output=True, text=True, timeout=60)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_partial_property_lock_during_rewrite(self):
        from Services.Composer import fix_voice, new_project
        project = new_project('变奏', build_score([[60, 62]]))
        fix_voice(project, 0, properties=('duration',))
        original = deepcopy(current(project))
        changed = build_score([[60, 64]])
        target = [dict(event_id='input-v0-e1')]
        with self.assertRaisesRegex(ValueError, 'out-of-scope'):
            rewrite(project, changed, writable=[dict(event_id='input-v0-e0')])
        rewrite(project, changed, writable=target)
        self.assertEqual(current(project)['score'], changed)
        self.assertEqual(current(project)['spec'], original['spec'])
        self.assertEqual(project['versions'][-2], original)
        saved = deepcopy(project)
        for score, reason in [(build_score([[60,dict(pitch=64,duration=[2,1])]]), 'locked_value_conflict'),
                              (build_score([[60]]), 'missing_locked_event'),
                              (build_score([[60],[dict(id='input-v0-e1',pitch=64)]]), 'locked_position_conflict')]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                rewrite(project, score, writable=target)
            self.assertEqual(project, saved)
        unlocked = deepcopy(original['spec'])
        unlocked['controls']['locked'].clear()
        with self.assertRaisesRegex(ValueError, 'removed a parent constraint'):
            rewrite(project, changed, writable=target, spec=unlocked)
        self.assertEqual(project, saved)

    def test_v0_cli_preserves_constraints_and_revision_history(self):
        score = build_score([[
            dict(id='entry', pitch=60, duration=[1, 3]),
            dict(id='anchor', pitch=62, duration=[2, 3]),
            dict(id='answer', pitch=64, duration=[1, 1]),
        ]])
        spec = empty_spec()
        spec['controls']['locked'].append(dict(
            id='keep', source=dict(material='theme'), target=dict(event_id='anchor', voice=0, start=[1, 3]),
            properties=dict(pitch=score['voices'][0][1]['pitch'], duration=[2, 3])))
        spec['controls']['hard'].append(dict(
            id='register', source=dict(part='lead'), kind='pitch_range', target=dict(voice=0), value=[60, 65]))
        legacy = dict(schema='musiclib.composer.project', schema_version=0, project_id='original',
                      title='变奏', metadata=dict(collection='study'), score=score, spec=spec)
        with TemporaryDirectory() as directory:
            source = Path(directory) / 'v0.json'
            target = Path(directory) / 'migrated.json'
            source.write_text(json.dumps(legacy), encoding='utf-8')
            self.run_python('-m', 'Services.Composer.cli', 'migrate', source, '--output', target)
            project = read_project(target)
            self.assertEqual(json.loads(source.read_bytes()), legacy)
            self.assertEqual(project['schema_version'], 1)
            for key in ('project_id', 'title', 'metadata'):
                self.assertEqual(project[key], legacy[key])
            parent = deepcopy(current(project))
            self.assertEqual(parent['spec'], spec)
            self.assertEqual(parent['score'], score)
            for index, pitch, error in ((1, 64, 'locked'), (2, 67, 'hard_constraint_violation')):
                bad = deepcopy(score)
                event = bad['voices'][0][index]
                event['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
                with self.assertRaisesRegex(ValueError, error):
                    rewrite(project, bad, writable=[dict(event_id=event['id'])])
                self.assertEqual(project['versions'], [parent])
            changed = deepcopy(score)
            changed['voices'][0][2]['pitch'] = build_score([[65]])['voices'][0][0]['pitch']
            rewrite(project, changed, writable=[dict(voice=0, start=[1, 1], end=[2, 1])])
            write_project(project, target)
            saved = read_project(target)
            again = migration(saved)
        self.assertEqual(again['project'], saved)
        self.assertFalse(again['migration']['created_new_version'])
        self.assertEqual(again['migration']['preserved_versions'], 2)
        first, child = again['project']['versions']
        self.assertEqual(first, parent)
        self.assertEqual(child['parent'], first['version_id'])
        self.assertEqual(child['operation']['changed_event_ids'], ['answer'])
        self.assertEqual(child['spec'], spec)
        self.assertEqual(child['score'], changed)
        self.assertEqual(verify(child['score'], child['spec'])['status'], 'passed')

    def test_plan_versions_retain_distinct_return_durations(self):
        base = Plan(key='C major', meter=(1, 4), parts={'lead': (60, 60)},
                    sections=[('A', 1), ('B', 1), ('C', 1), ('D', 1)])
        base = base.line('lead', [Note(60, 2, 'first'), Note(60, 2, 'second')])
        base = base.share('lead', source='A', target='C', fields=['theme'])
        for version, duration in ((1, [2, 1]), (2, [1, 1])):
            with self.subTest(version=version), TemporaryDirectory() as directory:
                result = solve(Plan.restore(dict(base.data, version=version)))
                project = result.select(result.candidates[0]).commit()
                path = Path(directory) / 'piece.json'
                write_project(project, path)
                restored = restore_selection(migration(read_project(path))['project'])
                self.assertEqual(restored.result.plan.data['version'], version)
                self.assertEqual([e['duration'] for e in restored.candidate.score['voices'][0]], [[2, 1], [2, 1]])
                link, = restored.candidate.evidence['returns']
                self.assertTrue(link['valid'])
                for field, event_id in (('source', 'first'), ('target', 'second')):
                    event, = link[field]
                    self.assertEqual((event['id'], event['duration']), (event_id, duration))

    def test_nested_revision_preserves_exact_grid_binding_and_field_locks(self):
        source = build_score([[
            dict(id='root', pitch=48, duration=[2, 3], velocity=71),
            dict(id='breath', pitch=None, duration=[1, 3]),
        ]])
        plan = Plan.movements(key='C major', meter=(4, 4), pickup=F(1, 3),
                              meter_changes={1: (2, 4), 2: (3, 8)},
                              movements={'I': {'A': {'up': 1, 'body': 1}}, 'II': {'A': {'end': 1}}},
                              parts={'lead': (60, 65), 'bass': (48, 48)})
        plan = plan.line('lead', [Note(60, F(1, 3), 'up'), Note([60, 62], F(7, 3), 'held'),
                                  Note([62, 64], F(1, 3), 'answer'), Note(65, F(5, 6), 'tail')])
        plan = plan.bind('bass', score=source, fit='loop').lock('lead', ['duration', 'onset'])
        result = solve(plan, max_solutions=None)
        original = next(row for row in result.candidates
                        if [e['pitch']['letter'] for e in row.score['voices'][0]] == ['C', 'C', 'D', 'F'])
        project = result.select(original).commit()
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'piece.json'
            write_project(project, path)
            self.run_python('-c', '''
import sys
from Services.Composer import read_project, restore_selection, solve, write_project
project = read_project(sys.argv[1])
parent = restore_selection(project)
window = parent.result.plan.span('II/A/end')
edit = parent.reopen(part='lead', beats=window, fields=['rhythm'])
result = solve(edit, max_solutions=None)
changed, = [row for row in result.candidates if row.score != parent.candidate.score]
result.select(changed).commit(project)
write_project(project, sys.argv[1])
''', path)
            revised = read_project(path)
        parent, child = revised['versions']
        self.assertEqual(parent, current(project))
        self.assertEqual(child['parent'], parent['version_id'])
        selected = restore_selection(revised)
        edit, candidate = selected.result.plan, selected.candidate
        self.assertEqual(edit.boundaries, (0, F(1, 3), F(7, 3), F(23, 6)))
        self.assertEqual(edit.span('I/A'), (0, F(7, 3)))
        self.assertEqual(edit.span('II'), (F(7, 3), F(23, 6)))
        self.assertEqual(edit.data['locks'], {'lead': ['duration', 'onset']})
        self.assertEqual(candidate.evidence['form'][2]['connections']['lead'], ['held'])
        self.assertEqual(candidate.harmony, original.harmony)
        expected = deepcopy(original.score)
        expected['voices'][0][2]['pitch'] = dict(letter='E', alter=0, octave=4)
        self.assertEqual(candidate.score, expected)
        self.assertEqual([e['duration'] for e in candidate.score['voices'][0]], [[1, 3], [7, 3], [1, 3], [5, 6]])
        binding = edit.data['bindings']['bass']
        self.assertEqual(binding['source'], source)
        self.assertEqual(candidate.evidence['bindings'], original.evidence['bindings'])
        events = candidate.evidence['bindings']['bass']['events']
        self.assertEqual(len(events), 8)
        for i, (event, record) in enumerate(zip(candidate.score['voices'][1], events, strict=True)):
            material = source['voices'][0][i % 2]
            duration = [1, 6] if i == 7 else material['duration']
            self.assertEqual(event, dict(material, id=record['id'], duration=duration))
            self.assertEqual(record, dict(id=event['id'], source=material['id'], cycle=i // 2,
                                          duration=duration, trimmed=[1, 6] if i == 7 else [0, 1]))
        retimed = deepcopy(candidate.score)
        retimed['voices'][0][2]['duration'] = [1, 2]
        retimed['voices'][0][3]['duration'] = [2, 3]
        report = verify_plan(edit, retimed, candidate.harmony)
        self.assertEqual({v['event']: v['fields'] for v in report['violations'] if v['kind'] == 'edit_lock'},
                         {'answer': ['duration'], 'tail': ['duration', 'onset']})
