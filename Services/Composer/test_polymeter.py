from copy import deepcopy
from fractions import Fraction as F
import json
import unittest

from Services.Composer import Grammar, Note, Plan, Relative, Rest, current, solve, verify_plan
from Services.Composer.generator_check import midi
from Services.Composer.generator_proof import replay_generator


class Polymeter(unittest.TestCase):
    def setUp(self):
        self.base = Plan(key='C major', meter=(4, 4), sections=[('A', 2), ('B', 1)],
                         parts={'lead': (60, 62), 'bass': (48, 48), 'pad': (55, 55)})

    def test_crossings_and_revision(self):
        plan = self.base.polymeter('bass', meter=(3, 4), bars=4)
        plan = plan.polymeter('lead', meter=(6, 8), bars=4, rhythms=[
            [Note(60, 3)], [Note([60, 62], 3, id='bridge')], [Rest(3)], [Note(Relative('degree', 1), 3)]])
        self.assertEqual(plan.part_boundaries('pad'), (0, 4, 8, 12))
        self.assertEqual(plan.part_boundaries('bass'), (0, 3, 6, 9, 12))
        self.assertEqual(plan.data['part_meters']['lead']['meters'], [[6, 8]] * 4)
        result = solve(plan, max_solutions=None)
        self.assertEqual({midi(c.score['voices'][0][1]) for c in result.candidates}, {60, 62})
        chosen = result.candidates[0]
        lead, bass, pad = chosen.score['voices']
        self.assertEqual([e['duration'] for e in lead], [[3, 1]] * 4)
        self.assertEqual([e['duration'] for e in bass], [[3, 1]] * 4)
        self.assertEqual([e['duration'] for e in pad], [[4, 1]] * 3)
        self.assertIsNone(lead[2]['pitch'])
        self.assertEqual(lead[1]['id'], 'bridge')
        bad = deepcopy(chosen.score)
        bad['voices'][1][0]['duration'], bad['voices'][1][1]['duration'] = [4, 1], [2, 1]
        report = verify_plan(plan, bad, chosen.harmony)
        self.assertIn(dict(kind='material', part='bass'), report['violations'])
        selection = result.select(chosen)
        project = json.loads(json.dumps(selection.commit()))
        version = current(project)
        self.assertEqual(Plan.restore(version['spec']['generator']['plan']).raw, plan.raw)
        self.assertEqual(replay_generator(version, None)['program'], 'passed')
        edit = selection.reopen(part='lead', beats=(3, 6), fields=['pitch'])
        revised = solve(edit, max_solutions=None)
        other = next(c for c in revised.candidates if midi(c.score['voices'][0][1]) != midi(lead[1]))
        child = current(revised.select(other).commit(project))
        self.assertEqual(replay_generator(child, version)['program'], 'passed')
        self.assertEqual(child['spec']['generator']['plan']['part_meters'], plan.data['part_meters'])

    def test_independent_changes_and_pickups(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 60), 'y': (48, 48)},
                    pickup=F(1, 2), meter_changes={2: (3, 4)})
        plan = base.polymeter('x', meter=(3, 8), bars=4, pickup=1, meter_changes={2: (5, 8)},
                              rhythms=[[Rest(1)], [F(1, 3), F(2, 3), F(1, 2)], None, [1, F(3, 2)]])
        self.assertEqual(plan.boundaries, (0, F(1, 2), F(9, 2), F(15, 2)))
        self.assertEqual(plan.part_boundaries('x'), (0, 1, F(5, 2), 5, F(15, 2)))
        self.assertEqual(plan.part_boundaries('y'), base.boundaries)
        restored = Plan.restore(json.loads(plan.raw))
        candidate, = solve(restored, max_solutions=None).candidates
        self.assertEqual([e['duration'] for e in candidate.score['voices'][0]],
                         [[1, 1], [1, 3], [2, 3], [1, 2], [5, 2], [1, 1], [3, 2]])
        self.assertEqual(verify_plan(restored, candidate.score, candidate.harmony)['status'], 'passed')
        for old in (self.base, base):
            self.assertNotIn('part_meters', old.data)
            self.assertEqual(Plan.restore(old.data).raw, old.raw)

    def test_invalid_and_conflicting_material(self):
        args = dict(meter=(3, 4), bars=4)
        for update in (dict(bars=0), dict(bars=3), dict(meter=(0, 4)), dict(meter_changes={4: (3, 4)}),
                       dict(meter_changes={0: (3, 4)}), dict(pickup=3), dict(pickup=0), dict(rhythms=[]),
                       dict(rhythms=[[4], [2], [3], [3]]), dict(rhythms=[[0, 3], None, None, None])):
            with self.subTest(update=update), self.assertRaises(ValueError):
                self.base.polymeter('lead', **{**args, **update})
        with self.assertRaises(ValueError):
            self.base.polymeter('missing', **args)
        grammar = Grammar.bar(4, [[1, 'C(4)']])
        for add in (lambda p: p.line('lead', [Note(60, 12)]), lambda p: p.rhythm('lead', [[4]]),
                    lambda p: p.rhythm_map('lead', [[[4]]] * 3), lambda p: p.texture('lead', 'B', 'silent'),
                    lambda p: p.propose('lead', grammar, hard=True), lambda p: p.polymeter('lead', **args)):
            with self.assertRaises(ValueError):
                add(self.base).polymeter('lead', **args)
            with self.assertRaises(ValueError):
                add(self.base.polymeter('lead', **args))

    def test_restore_recomputes_grid_and_line(self):
        plan = self.base.polymeter('lead', meter=(3, 4), bars=4)
        for key, value in (('meters', [[2, 4]] * 4), ('pickup', [1, 2]), ('boundaries', [[0, 1], [12, 1]])):
            data = plan.data
            data['part_meters']['lead'][key] = value
            with self.assertRaises(ValueError):
                Plan.restore(data)
        data = plan.data
        line = data['lines']['lead']
        line[0]['duration'], line[1]['duration'] = [2, 1], [4, 1]
        with self.assertRaises(ValueError):
            Plan.restore(data)
        for update in (dict(lines={}), dict(version=1), dict(part_meters={}), dict(rhythms={'lead': []})):
            with self.assertRaises(ValueError):
                Plan.restore({**plan.data, **update})
