from copy import deepcopy
from fractions import Fraction as F
import json
import unittest

from Services.Composer import (Note, Plan, Rest, chord_tone_on_downbeat, compile_plan, current,
                               generator_certificate, music_rule, recheck, solve, verify_plan)
from Services.Composer.generator_proof import replay_generator


class MeterMap(unittest.TestCase):
    def setUp(self):
        self.base = Plan(key='C major', meter=(4,4), sections=[('intro',1), ('A',1), ('B',1)],
                         parts={'x': (60,64)}, pickup=F(1,2), meter_changes={1:(3,4), 2:(5,8)})

    def test_restore_and_tamper(self):
        plan = Plan.restore(json.loads(self.base.raw))
        self.assertEqual(plan.boundaries, (0, F(1,2), F(7,2), 6))
        bad = plan.data
        bad['boundaries'][2] = [3,1]
        with self.assertRaises(ValueError):
            Plan.restore(bad)
        with self.assertRaises(ValueError):
            self.base.line('x', [Note(60,12)])
        with self.assertRaises(ValueError):
            self.base.progression([(1,'I'), (5,'I')], keys={'A':'D major'})
        for version in (1,2):
            legacy = Plan(key='C major', meter=(1,4), sections=[('A',2)], parts={'x':(60,60)})
            restored = Plan.restore(dict(legacy.data, version=version))
            self.assertEqual(restored.boundaries, (0,1,2))
            result = solve(restored)
            project = result.select(result.candidates[0]).commit()
            self.assertEqual(replay_generator(current(project), None)['program'], 'passed')

    def test_edit_and_replay(self):
        plan = self.base.line('x', [Note(62,F(1,2)), Note(60,F(10,3),'held'), Note([60,64],F(13,6))])
        plan = plan.require(chord_tone_on_downbeat('x'))
        result = solve(plan, order='segmented', max_solutions=None)
        self.assertEqual(len(result.candidates), 2)
        parent = result.select(next(x for x in result.candidates if x.score['voices'][0][-1]['pitch']['letter']=='C'))
        project = parent.commit()
        self.assertIn('held', parent.candidate.evidence['form'][2]['connections']['x'])
        with self.assertRaises(ValueError):
            parent.reopen(part='x', beats=(5,7), fields=['pitch'])
        edit = parent.reopen(part='x', beats=(F(7,2),6), fields=['pitch'])
        revised = solve(edit, max_solutions=None)
        changed = next(x for x in revised.candidates if x.score['voices'][0][-1]['pitch']['letter']=='E')
        self.assertEqual(recheck(edit, changed.score, changed.harmony)['report'], changed.evidence)
        revised.select(changed).commit(project)
        self.assertEqual(replay_generator(current(project), current(project,'v1'))['program'], 'passed')
        bad = deepcopy(changed.score)
        bad['voices'][0][1]['pitch']['letter'] = 'D'
        violations = verify_plan(edit, bad, changed.harmony)['violations']
        self.assertIn(2, [v['bar'] for v in violations if v['kind']=='downbeat'])
        self.assertIn('expectedBeats : Duration := NNRat.divNat 6 1', generator_certificate(plan, changed.score, changed.harmony)['source'])

    def test_rhythm_alternatives(self):
        plan = self.base.rhythm('x', [[Rest(F(1,2))], [Note(60,3)], [Note(62,3)],
                                      [Note(64,F(5,2))], [Note(60,1), Rest(F(3,2))]])
        plan = plan.require(chord_tone_on_downbeat('x')).require(music_rule('third','pitch','x',allowed=[64]), section='B')
        self.assertEqual([len(opts) for opts in compile_plan(plan).rhythm.values()], [1,2,2])
        for propagation in (False,True):
            result = solve(plan, propagate=propagation, max_solutions=None)
            chosen, = result.candidates
            self.assertEqual(chosen.evidence['totals'], [[6,1]])
            self.assertEqual(chosen.evidence['formal_rules'][0]['checks'][0]['start'], [7,2])
