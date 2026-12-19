from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from examples.composer_movements import development_choices, material_stats
from Services.Composer import (Note, Plan, Rest, audit_generator, build_score, current,
                               evidence_coverage, solve, verify_plan)
from Services.Composer.generator_check import midi, recheck
from Services.Composer.generator_proof import replay_generator


def variation():
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 72)})
    plan = plan.line('x', [Note(60), Note(62), Note(64), Note(67),
                           Note([67, 69]), Note([63, 65], '1/2'), Note([62, 64], '1/2'),
                           Note([64, 66]), Note([67, 69])])
    return plan.develop('x', (0, 4), at=4, anchors=[(3, 0), (0, 2), (2, 3), (3, 4)], transpose=2)


class Development(unittest.TestCase):
    def test_repetition_without_development(self):
        plan = Plan.movements(key='C major', meter=(4, 4), parts={'lead': (60, 72)},
                              movements={'I': {'theme': {'a': 16}, 'development': {'a': 16}},
                                         'II': {'return': {'a': 16}, 'coda': {'a': 80}}})
        source = build_score([[60, 64, None, 67]])
        plan = plan.bind('lead', score=source, fit='loop')
        plan = plan.share('lead', source='I/theme', target='II/return', fields=['theme'])
        candidate, = solve(plan, max_solutions=1).candidates
        self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')
        self.assertEqual(material_stats(plan, candidate.score),
                         dict(expanded_beats=[512, 1], distinct_bars=1, repeated_bars=127,
                              repeated_beats=[508, 1], development_changes=0, return_changes=0))

    def test_development_candidates_and_return(self):
        base = Plan.movements(key='C major', meter=(4, 4), parts={'lead': (60, 72)},
                              movements={'I': {'theme': {'a': 1}, 'development': {'a': 1}},
                                         'II': {'return': {'a': 1}, 'coda': {'a': 1}}})
        theme = [60, 62, 64, 67]
        for last in (67, [67, 69]):
            pitches = theme + [62, 64, 64, last] + theme
            plan = base.line('lead', [Note(p) for p in pitches] + [Note([60, 62], 4)])
            plan = plan.share('lead', source='I/theme', target='II/return', fields=['theme'])
            plan = plan.develop('lead', (0, 2), at=4, transpose=2)
            result = solve(plan, max_solutions=None)
            parent = next(c for c in result.candidates if midi(c.score['voices'][0][7]) == 67)
            selected = result.select(parent)
            project = selected.commit()
            if last == 67:
                self.assertEqual(len(result.candidates), 2)
                with self.assertRaisesRegex(ValueError, 'distinct development'):
                    development_choices(selected, 17)
                continue
            self.assertEqual(development_choices(selected, 17), dict(changes=1, changed_onsets=[[7, 1]]))
            version = current(project)
            original = Plan.restore(version['spec']['generator']['plan'])
            stats = material_stats(original, version['score'])
            self.assertEqual((stats['development_changes'], stats['return_changes']), (2, 0))
            wrong = deepcopy(version['score'])
            wrong['voices'][0][9]['pitch']['alter'] += 1
            self.assertEqual(material_stats(original, wrong)['return_changes'], 1)
            edit = selected.reopen(part='lead', beats=original.span('II/return'), fields=['pitch'])
            report = verify_plan(edit, wrong, parent.harmony)
            self.assertIn('return', {v['kind'] for v in report['violations']})
            self.assertEqual(recheck(edit, wrong, parent.harmony)['report'], report)

    def test_restore_selection_across_processes(self):
        import subprocess
        import sys
        from Services.Composer import read_project, restore_selection, write_project

        plan = Plan(key='C major',meter=(1,4),sections=[('A',1),('B',1)],parts={'x':(60,64)})
        plan = plan.line('x',[Note(60),Note([62,64])])
        result = solve(plan,max_solutions=None)
        project = result.select(result.candidates[0]).commit()
        with TemporaryDirectory() as directory:
            path = Path(directory)/'piece.json'
            write_project(project,path)
            program = '''
import sys
from Services.Composer import current, music_rule, read_project, restore_selection, solve, write_project
project = read_project(sys.argv[1])
selected = restore_selection(project)
edit = selected.reopen(part='x',beats=(1,2),fields=['pitch'])
original = current(project)['score']['voices'][0][1]['pitch']
from Services.Composer.composer import _midi_pitch
replacement = 64 if _midi_pitch(original)==62 else 62
edit = edit.require(music_rule('changed','pitch','x',allowed=[replacement]),section='B')
result = solve(edit,max_solutions=1)
result.select(result.candidates[0]).commit(project)
write_project(project,sys.argv[1])
'''
            ran = subprocess.run([sys.executable,'-c',program,str(path)],capture_output=True,text=True)
            self.assertEqual(ran.returncode,0,ran.stderr)
            revised = read_project(path)
        parent,child = revised['versions']
        self.assertEqual(parent,project['versions'][0])
        self.assertEqual(child['parent'],parent['version_id'])
        self.assertEqual(child['score']['voices'][0][0],parent['score']['voices'][0][0])
        self.assertNotEqual(child['score']['voices'][0][1]['pitch'],parent['score']['voices'][0][1]['pitch'])
        self.assertEqual(replay_generator(child,parent)['program'],'passed')
        snapshot = deepcopy(revised)
        restored = restore_selection(revised)
        restored.candidate.score['voices'][0][0]['pitch']['octave'] += 1
        self.assertEqual(revised,snapshot)
        from Services.Composer.composer import digest
        bad = deepcopy(revised)
        frozen = current(bad)['spec']['generator']
        frozen['assignment'] = {}
        frozen['identity'] = digest([child['version_id'],{k:v for k,v in frozen.items() if k!='identity'}])
        bad['versions'][-1]['spec_sha256'] = digest(bad['versions'][-1]['spec'])
        with self.assertRaisesRegex(ValueError,'decision|assignment'):
            restore_selection(bad)
        bad = deepcopy(revised)
        bad['versions'][0]['parent'] = child['version_id']
        with self.assertRaises(ValueError):
            restore_selection(bad)
        bad = deepcopy(revised)
        bad['versions'].append(deepcopy(parent))
        with self.assertRaisesRegex(ValueError,'duplicate'):
            restore_selection(bad)

    def test_recombine_and_edit(self):
        plan = variation()
        for propagate in (True, False):
            result = solve(Plan.restore(plan.data), propagate=propagate, max_solutions=None)
            self.assertEqual(len(result.candidates), 2)
            self.assertEqual({tuple(map(midi, c.score['voices'][0][4:])) for c in result.candidates},
                             {(69, k, 62, 66, 69) for k in (63, 65)})
        parent = result.candidates[0]
        selection = result.select(parent)
        project = selection.commit()
        self.assertEqual(replay_generator(current(project), None)['program'], 'passed')
        edit = selection.reopen(part='x', beats=(5, 6), fields=['pitch'])
        child = solve(edit, max_solutions=None)
        self.assertEqual(len(child.candidates), 2)
        score = deepcopy(parent.score)
        score['voices'][0][6]['pitch']['alter'] += 2
        full = verify_plan(edit, score, parent.harmony)
        self.assertEqual(recheck(edit, score, parent.harmony)['report'], full)
        self.assertIn('motive', {r['kind'] for r in full['violations']})
        coverage = evidence_coverage(plan, score, parent.harmony)
        row, = [r for r in coverage['rules'] if r['rule']['kind'] == 'motive']
        self.assertFalse(row['truth'])
        self.assertEqual(len(row['instances'][0]['anchors']), 4)

    def test_replace_one_development_preserves_other_targets(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1), ('C', 1)],
                    parts={'x': (60, 72)})
        plan = plan.line('x', [Note(60), Note(64), Note(), Note(), Note(), Note()])
        plan = plan.develop('x', (0, 2), at=2, transpose=2).develop('x', (0, 2), at=4, reverse=True)
        result = solve(plan, max_solutions=1)
        selected = result.select(result.candidates[0])
        project = selected.commit()
        edit = selected.reopen(part='x', beats=(2, 4), fields=['pitch'])
        changed = edit.develop('x', (0, 2), at=2, axis=64, replace=True)
        self.assertEqual(changed.data['motives'][1:], plan.data['motives'][1:])
        self.assertEqual(len(changed.data['motives']), 2)
        revised = solve(changed, max_solutions=1)
        revised.select(revised.candidates[0]).commit(project)
        parent, child = project['versions']
        self.assertEqual(list(map(midi, parent['score']['voices'][0])), [60, 64, 62, 66, 64, 60])
        self.assertEqual(list(map(midi, child['score']['voices'][0])), [60, 64, 68, 64, 64, 60])
        self.assertEqual(replay_generator(child, parent)['program'], 'passed')
        with self.assertRaisesRegex(ValueError, 'locked'):
            edit.develop('x', (0, 2), at=4, replace=True)
        with self.assertRaisesRegex(ValueError, 'unique'):
            edit.develop('x', (0, 1), at=2, replace=True)
        duplicate = edit.develop('x', (0, 2), at=2, transpose=2)
        with self.assertRaisesRegex(ValueError, 'unique'):
            duplicate.develop('x', (0, 2), at=2, replace=True)

    def test_exchange_reversed_material_in_nested_phrase(self):
        from Services.Composer import build_score, extract_pattern, read_project, transform, write_project
        plan = Plan.movements(key='C major', meter=(4, 4), movements={'I': {'A': {'a': 1, 'b': 1, 'c': 1}}},
                              parts={'x': (55, 79), 'y': (55, 79)})
        source = build_score([[60, None, 64, 67]])
        motif = extract_pattern(source, key='C major', harmony=['I'], width=4)
        moved = transform(motif, transpose=1, reverse=True, axis=64, stretch='1/2')
        plan = plan.line('x', [Note(60, 4), *moved, Note(64, 2), Note(67, 4)])
        plan = plan.line('y', [Note(64, 4), Note(65, 3), Rest(), Note(69, 4)])
        plan = plan.ensemble({'x': 'violin', 'y': 'viola'})
        result = solve(plan, max_solutions=1)
        selected = result.select(result.candidates[0])
        project = selected.commit()
        parent = deepcopy(current(project))
        beats = plan.span('I/A/b')
        child = selected.swap_parts('x', 'y', beats=beats)
        revised = solve(child, max_solutions=1)
        chosen = revised.candidates[0]
        revised.select(chosen).commit(project)
        self.assertEqual(project['versions'][0], parent)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / 'swap.json'
            write_project(project, path)
            project = read_project(path)
        self.assertEqual(project['versions'][0]['spec_sha256'], parent['spec_sha256'])
        self.assertEqual(project['versions'][0]['score'], parent['score'])
        version = current(project)
        self.assertEqual(version['spec']['instruments'], parent['spec']['instruments'])
        self.assertEqual(replay_generator(version, parent)['program'], 'passed')
        for i, target in enumerate(('x', 'y')):
            before = parent['score']['voices'][i]
            after = version['score']['voices'][i]
            source_line = parent['score']['voices'][1-i]
            self.assertEqual((after[0], after[-1]), (before[0], before[-1]))
            for event, old in zip(after[1:-1], source_line[1:-1], strict=True):
                self.assertEqual((event['pitch'], event['duration']), (old['pitch'], old['duration']))
                self.assertNotEqual(event['id'], old['id'])
                history = chosen.mapping['p:' + event['id']]['item']['origin']
                self.assertEqual(history[-1]['source'], old['id'])
                self.assertEqual(history[-1]['target'], target)
        original_ids = [item['id'] for item in reversed(source['voices'][0])]
        self.assertEqual([item['origin'][0]['source'] for item in child.data['lines']['y'][1:5]], original_ids)
        with self.assertRaisesRegex(ValueError, 'cuts through'):
            selected.swap_parts('x', 'y', beats=(4, 5))
        locked = solve(plan.lock('x', ['pitch']), max_solutions=1)
        with self.assertRaisesRegex(ValueError, 'locked'):
            locked.select(locked.candidates[0]).swap_parts('x', 'y', beats=beats)

    def test_exchange_preserves_ranges_and_bindings(self):
        from Services.Composer import build_score
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={'low': (48, 55), 'high': (60, 72)}).line('low', [Note(48, 4)])
        result = solve(plan.line('high', [Note(60, 4)]), max_solutions=1)
        selected = result.select(result.candidates[0])
        self.assertFalse(solve(selected.swap_parts('high', 'low', beats=(0, 4))).feasible)
        with self.assertRaisesRegex(ValueError, 'distinct'):
            selected.swap_parts('low', 'low', beats=(0, 4))
        bound = solve(plan.bind('high', score=build_score([[60, 62, 64, 65]])), max_solutions=1)
        with self.assertRaisesRegex(ValueError, 'binding|locked'):
            bound.select(bound.candidates[0]).swap_parts('low', 'high', beats=(0, 4))

    def test_rest_invalid_indices_and_reversal(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 2)], parts={'x': (60, 72)})
        plan = plan.line('x', [Note(60), Rest(), Note(64), Note([60, 64], 2), Note([64, 68])])
        for anchors in ([], [[-1, 0]], [(False, 0)], [(1, 0), (2, 0)], [(1,)], '1'):
            with self.assertRaisesRegex(ValueError, 'anchors'):
                plan.develop('x', (0, 3), at=3, anchors=anchors)
        for anchors in ([(1, 0)], [(3, 0)], [(2, 2)]):
            self.assertFalse(solve(plan.develop('x', (0, 3), at=3, anchors=anchors)).feasible)
        mapped = plan.develop('x', (0, 3), at=3, anchors=[(0, 0), (2, 1)], reverse=True, axis=64)
        candidate, = solve(mapped, max_solutions=None).candidates
        self.assertEqual(list(map(midi, candidate.score['voices'][0][3:])), [64, 68])
        self.assertFalse(solve(plan.develop('x', (0, 3), at=3)).feasible)

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_motive_kernel(self):
        plan = variation()
        candidate = solve(plan).candidates[0]
        with TemporaryDirectory() as directory:
            for i in (0, 1):
                score = deepcopy(candidate.score)
                score['voices'][0][6]['pitch']['alter'] += i
                cert = audit_generator(plan, score, candidate.harmony, Path(directory) / f'Anchors{i}.lean',
                                       Path(os.environ['COMPOSER_LEAN_ROOT']))
                self.assertIn('ComposerProof.motive_0_checked', cert['axioms'])
                self.assertEqual(cert['program'], 'failed' if i else 'passed')
