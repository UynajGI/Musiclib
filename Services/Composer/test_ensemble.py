from copy import deepcopy
import json
import unittest

from Services.Composer import (Note, Plan, Relative, Rest, build_score, current, expand_ensemble,
                               keyboard_reduction, solve, verify_plan)


class DraftAssignment(unittest.TestCase):
    def setUp(self):
        from Services.Composer import Draft
        plan = Plan(key='C major', meter=(2,4), sections=[('A',1)],
                    parts={'top':(60,64), 'low':(48,64), 'inner':(60,67)})
        plan = plan.harmony(['I','V']).rhythm('inner', [[Note([60,62],2)], [Rest(),Note()]])
        plan = plan.lock('low', ['duration','pitch','rest'])
        self.theme = build_score([[dict(id='theme', pitch=48), dict(id='gap', pitch=None)]])
        self.materials = {'theme':dict(score=self.theme, parts=['top','low'])}
        self.players = {'top':['violin'], 'low':['flute','cello'], 'inner':['viola']}
        self.plan = plan
        self.draft = Draft(plan, materials=self.materials, players=self.players)

    def test_draft_round_trip_and_search(self):
        from Services.Composer import Draft, restore_selection
        snapshot = self.draft.raw
        restored = Draft.restore(json.loads(snapshot))
        self.assertEqual(restored.raw, snapshot)
        self.assertEqual(restored.data['status'], 'draft')
        self.assertEqual(restored.data['plan'], self.plan.data)
        self.assertEqual(restored.data['players'], self.players)
        self.assertEqual(restored.data['materials'], self.materials)
        result, report = restored.solve(seed=7)
        self.assertEqual(report['status'], 'feasible')
        self.assertEqual(report['placement'], {'theme':'low'})
        self.assertEqual(report['assignment']['low'], 'cello')
        self.assertEqual(len(report['attempts']), 4)
        self.assertEqual(report['nodes'], sum(r['nodes'] for r in report['attempts']))
        chosen, = result.candidates
        self.assertEqual(chosen.score['voices'][1], self.theme['voices'][0])
        self.assertEqual(result.plan.data['locks'], self.plan.data['locks'])
        self.assertEqual(verify_plan(result.plan, chosen.score, chosen.harmony)['status'], 'passed')
        project = result.select(chosen).commit()
        self.assertEqual(restore_selection(project).candidate.score, chosen.score)
        self.assertEqual(restored.raw, snapshot)

    def test_independent_scores_with_the_same_ids(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from Services.Composer import Draft, read_project, restore_selection, write_project

        high = build_score([[dict(pitch=64, velocity=61, source={'label':'A'}),dict(id='keep',pitch=62)]])
        low = build_score([[48, None]])
        materials = {'upper':dict(score=high,parts=['top']), 'lower':dict(score=low,parts=['low'])}
        before = deepcopy(materials)
        draft = Draft(self.plan, materials=materials, players=self.players)
        result, report = draft.solve()
        candidate, = result.candidates
        top, bass, _ = candidate.score['voices']
        self.assertNotEqual(top[0]['id'], bass[0]['id'])
        self.assertEqual(top[1], high['voices'][0][1])
        self.assertEqual(bass[1], low['voices'][0][1])
        self.assertEqual(materials, before)
        self.assertEqual(Draft.restore(draft.data).solve()[0].candidates, result.candidates)
        with TemporaryDirectory() as folder:
            path = Path(folder)/'draft.json'
            write_project(result.select(candidate).commit(), path)
            restored = restore_selection(read_project(path)).candidate
        for name, part in report['placement'].items():
            line = restored.score['voices'][self.plan.data['names'].index(part)]
            for event, source in zip(line, before[name]['score']['voices'][0], strict=True):
                self.assertEqual(dict(event, id=source['id']), source)
                item = restored.mapping['p:'+event['id']]['item']
                self.assertEqual(item['origin'], [dict(material=name, source=source['id'])])

    def test_reserved_rhythm_and_generated_ids(self):
        from Services.Composer import Draft
        plan = self.plan.rhythm('inner', [[Note(62,2,id='reserved')]])
        score = build_score([[dict(id='reserved',pitch=48),dict(id='g:top:0:0',pitch=50)]])
        draft = Draft(plan, materials={'bass':dict(score=score,parts=['low'])}, players=self.players)
        result, _ = draft.solve()
        top, low, inner = result.candidates[0].score['voices']
        self.assertEqual(top[0]['id'], 'g:top:0:0')
        self.assertEqual(inner[0]['id'], 'reserved')
        self.assertTrue(all(e['id'].startswith('draft:') for e in low))

    def test_distinct_targets_and_budgets(self):
        from Services.Composer import Draft
        high = build_score([[dict(id='first',pitch=64),dict(id='second',pitch=62)]])
        materials = {**self.materials, 'upper':dict(score=high, parts=['top'])}
        draft = Draft(self.plan, materials=materials, players=self.players)
        result, report = draft.solve(max_assignments=1)
        self.assertIsNone(result)
        self.assertEqual(report['attempts'][0]['stop'], 'part_collision')
        self.assertEqual(report['status'], 'budget_exhausted')
        result, report = draft.solve(max_nodes=1)
        self.assertIsNone(result)
        self.assertEqual(report['nodes'], 1)
        self.assertEqual(report['status'], 'budget_exhausted')
        result, report = draft.solve()
        self.assertEqual(report['placement'], {'upper':'top', 'theme':'low'})
        self.assertEqual(result.candidates[0].score['voices'][0], high['voices'][0])
        impossible = Draft(self.plan, materials=materials, players={**self.players, 'low':['flute']})
        result, report = impossible.solve()
        self.assertIsNone(result)
        self.assertEqual(report['status'], 'infeasible_in_domain')

    def test_invalid_draft(self):
        from Services.Composer import Draft
        for field, value in [('version',2), ('status','complete'), ('players',{})]:
            with self.assertRaises(ValueError):
                Draft.restore({**self.draft.data,field:value})
        for targets in ([], ['inner'], ['top','top'], ['unknown']):
            with self.assertRaisesRegex(ValueError, 'free target'):
                Draft(self.plan, materials={'theme':dict(score=self.theme, parts=targets)}, players=self.players)


class EnsembleMerge(unittest.TestCase):
    def setUp(self):
        score = build_score([
            [dict(pitch=None, duration=[1, 2]), dict(id='merge:wind:0', pitch=62, velocity=91),
             dict(pitch=None, duration=[5, 2])],
            [dict(pitch=None, duration=[3, 2]), dict(id='answer', pitch=65, articulation='staccato'),
             dict(pitch=None, duration=[3, 2])],
            [dict(pitch=None, duration=[3, 1]), dict(id='tail', pitch=67, duration=[1, 2]),
             dict(pitch=None, duration=[1, 2])],
        ])
        self.plan = Plan.from_score(score, names=['a', 'b', 'c']).lock('a', ['onset', 'duration', 'pitch', 'rest'])
        self.plan = self.plan.ensemble({'a': 'violin', 'b': 'viola', 'c': 'cello'})
        self.source = solve(self.plan, max_solutions=1).candidates[0]
        self.args = self.plan, self.source.score, self.source.harmony, {'wind': ['tuba', 'clarinet_bb']}
        self.merges = {'wind': ['c', 'a', 'b']}

    def test_merge_and_reassign_then_reduce_original_to_one_lane(self):
        original = deepcopy(self.source.score)
        result, report = expand_ensemble(*self.args, merges=self.merges)
        self.assertEqual(report['status'], 'feasible')
        self.assertEqual(report['assignment']['wind'], 'clarinet_bb')
        self.assertEqual([r['status'] for r in report['attempts']], ['infeasible_in_domain', 'feasible'])
        self.assertEqual(json.loads(json.dumps(report)), report)
        mapping = report['merged']['wind']
        self.assertEqual([(r['part'], r['event'], r['start'], r['end']) for r in mapping], [
            ('a', 'merge:wind:0', [1, 2], [3, 2]), ('b', 'answer', [3, 2], [5, 2]),
            ('c', 'tail', [3, 1], [7, 2])])
        candidate = result.candidates[0]
        version = current(result.select(candidate).commit())
        frozen = version['spec']['generator']
        restored = Plan.restore(frozen['plan'])
        self.assertEqual(frozen['harmony'], self.source.harmony)
        self.assertEqual(restored.data['locks'], self.plan.data['locks'])
        self.assertEqual(verify_plan(restored, version['score'], frozen['harmony'])['status'], 'passed')
        self.assertEqual(version['score']['voices'][:3], original['voices'])
        merged = version['score']['voices'][3]
        self.assertEqual([e['duration'] for e in merged if e['pitch'] is None], [[1, 2]] * 3)
        self.assertEqual([e for e in merged if e['pitch'] is not None],
                         [dict(v[1], id=r['target_event']) for v, r in zip(original['voices'], mapping, strict=True)])
        self.assertEqual([r['written'] for r in candidate.evidence['players'] if r['part'] == 'wind'], [64, 67, 69])
        ids = [e['id'] for v in candidate.score['voices'] for e in v]
        self.assertEqual(len(ids), len(set(ids)))
        reduced, report = keyboard_reduction(self.plan, self.source.score, preserve=['b', 'c'])
        self.assertEqual(report['preserve'], ['a', 'b', 'c'])
        self.assertEqual(len(reduced.data['names']), 1)
        piano = solve(reduced, max_solutions=1).candidates[0]
        self.assertEqual([e for e in piano.score['voices'][0] if e['pitch'] is not None],
                         [v[1] for v in original['voices']])
        self.assertEqual(self.source.score, original)

    def test_overlap_returns_exact_window_before_player_search(self):
        for pitch in (60, 64):
            plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (60, 67), 'b': (60, 67)})
            plan = plan.line('a', [Note(60, 3, 'held'), Rest()]).lock('a', ['pitch'])
            plan = plan.line('b', [Rest((3, 2)), Note(pitch, (1, 2), 'attack'), Rest(2)])
            plan = plan.ensemble({'a': 'violin', 'b': 'viola'})
            source = solve(plan, max_solutions=1).candidates[0]
            result, report = expand_ensemble(plan, source.score, source.harmony, {'wind': ['flute']},
                                             merges={'wind': ('a', 'b')})
            self.assertIsNone(result)
            self.assertEqual((report['status'], report['attempts'], report['nodes']), ('infeasible_in_domain', [], 0))
            self.assertEqual(report['conflict'], dict(kind='merge_overlap', target='wind', parts=['a', 'b'],
                                                       events=['held', 'attack'], start=[3, 2], end=[2, 1]))

    def test_invalid_sources_and_ambiguous_targets(self):
        for origins in ('ab', ['a'], ['a', 'a'], ['a', 'unknown']):
            with self.subTest(origins=origins), self.assertRaisesRegex(ValueError, 'merge'):
                expand_ensemble(*self.args, merges={'wind': origins})
        for options in (dict(lines={'wind': [Note(60, 4)]}), dict(doublings={'wind': ('a', 0)}),
                        dict(replacements={'a': [Rest(4)]})):
            with self.subTest(options=options), self.assertRaisesRegex(ValueError, 'merge'):
                expand_ensemble(*self.args, merges=self.merges, **options)

    def test_source_tampering_is_rejected_in_both_arrangements(self):
        for part, index, change in ((0, 1, dict(id='changed')), (1, 1, dict(articulation='tenuto')),
                                    (0, 0, dict(pitch=deepcopy(self.source.score['voices'][0][1]['pitch'])))):
            wrong = deepcopy(self.source.score)
            wrong['voices'][part][index].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'invalid source score'):
                expand_ensemble(self.plan, wrong, self.source.harmony, self.args[-1], merges=self.merges)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, 'invalid source score'):
                keyboard_reduction(self.plan, wrong)


class ReductionLocks(unittest.TestCase):
    def test_span_limit_at_a_late_attack_with_locked_sustains(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={p: (48, 72) for p in ('bass', 'middle', 'top')})
        for part, pitch in (('bass', 48), ('middle', 60)):
            plan = plan.line(part, [Note(pitch, 3, part), Rest()]).lock(part, ['duration'])
        plan = plan.line('top', [Rest(2), Note(65, 1, 'attack'), Rest()]).lock('top', ['pitch'])
        source = solve(plan, max_solutions=1).candidates[0]
        reduced, report = keyboard_reduction(plan, source.score, hand_span=5)
        self.assertEqual(report['omitted'], [])
        self.assertEqual([(r['event'], r['hand'], r['end']) for r in report['kept']],
                         [('bass', 'left', [3, 1]), ('middle', 'right', [3, 1]), ('attack', 'right', [3, 1])])
        piano = solve(reduced, max_solutions=1).candidates[0]
        self.assertTrue(all(line[-1]['pitch'] is None and line[-1]['duration'] == [1, 1]
                            for line in piano.score['voices']))
        missing, report = keyboard_reduction(plan, source.score, hand_span=4)
        self.assertIsNone(missing)
        self.assertEqual(report['conflict'], dict(kind='hand_conflict', part='top', event='attack',
                                                  start=[2, 1], end=[3, 1], concert=65))
        wrong = deepcopy(source.score)
        wrong['voices'][1][0]['duration'] = [2, 1]
        wrong['voices'][1][1]['duration'] = [2, 1]
        with self.assertRaisesRegex(ValueError, 'material'):
            keyboard_reduction(plan, wrong, hand_span=4)

    def test_rhythm_lock_rechecks_the_realized_bar(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 72)})
        plan = plan.rhythm('x', [[Note(60, 2), Rest(2)]]).lock('x', ['onset', 'duration', 'rest'])
        source = solve(plan, max_solutions=1).candidates[0]
        reduced, report = keyboard_reduction(plan, source.score)
        self.assertEqual(report['preserve'], ['x'])
        self.assertEqual(report['kept'][0]['end'], [2, 1])
        self.assertTrue(solve(reduced, max_solutions=1).feasible)
        wrong = deepcopy(source.score)
        wrong['voices'][0][0]['duration'] = [3, 1]
        wrong['voices'][0][1]['duration'] = [1, 1]
        for variant in (plan, plan.harmony(['I', 'V'])):
            with self.subTest(chords=variant.data['chords']):
                self.assertEqual(keyboard_reduction(variant, source.score), (reduced, report))
                with self.assertRaisesRegex(ValueError, 'rhythm'):
                    keyboard_reduction(variant, wrong)

    def test_selected_harmony_for_chord_relative_pitch(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 71)})
        plan = plan.harmony(['I', 'V']).line('x', [Note(Relative('chord', 1), 4, 'root')]).lock('x', ['pitch'])
        source = solve(plan, max_solutions=1).candidates[0]
        reduced, report = keyboard_reduction(plan, source.score, harmony=source.harmony)
        self.assertEqual(report['kept'][0]['octaves'], 0)
        self.assertEqual(solve(reduced, max_solutions=1).candidates[0].score, source.score)
        other = ['V' if source.harmony == ['I'] else 'I']
        with self.assertRaisesRegex(ValueError, 'material'):
            keyboard_reduction(plan, source.score, harmony=other)
        self.assertEqual(keyboard_reduction(plan, source.score), (reduced, report))
        wrong = deepcopy(source.score)
        wrong['voices'][0][0]['pitch']['letter'] = 'D'
        with self.assertRaisesRegex(ValueError, 'harmony'):
            keyboard_reduction(plan, wrong)

    def test_edit_lock_prevents_displacement_of_untouched_voice(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'high': (109, 109), 'low': (60, 62)})
        result = solve(plan, max_solutions=1)
        edited = result.select(result.candidates[0]).reopen(part='low', beats=(0, 4), fields=['rhythm'])
        revision = solve(edited, max_solutions=1).candidates[0]
        reduced, report = keyboard_reduction(edited, revision.score, harmony=revision.harmony)
        self.assertIsNone(reduced)
        self.assertEqual(report['preserve'], ['high'])
        self.assertEqual(report['conflict']['kind'], 'range')
        self.assertEqual(report['conflict']['concert'], 109)
