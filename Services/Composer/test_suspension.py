from copy import deepcopy
import unittest

from Services.Composer import Note, Plan, Rest, current, solve, verify_plan
from Services.Composer.generator_check import recheck
from Services.Composer.generator_harmony import suspension, suspension_spans


def progression(style):
    plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                parts={p: (40, 79) for p in 'satb'})
    plan = plan.progression([(2, 'V7'), (2, 'I')], chorale=style)
    for part, left, right in [('a', 71, 72), ('t', 62, 67), ('b', 55, 48)]:
        plan = plan.line(part, [Note(left, 2), Note(right, 2)])
    return plan


def figured():
    return suspension(progression('figured'), 's', slot=1)


class Suspension(unittest.TestCase):
    def test_explicit_figured_only(self):
        for style in (True, False):
            with self.assertRaises(ValueError):
                suspension(progression(style), 's', slot=1)
        base = progression('figured')
        for part, slot in [('s', 0), ('a', 2), ('s', True), ('b', 1), ('other', 1)]:
            with self.assertRaises(ValueError):
                suspension(base, part, slot=slot)
        with self.assertRaises(ValueError):
            suspension(figured(), 't', slot=1)
        self.assertNotIn('suspensions', base.data)
        self.assertFalse(solve(base.line('s', [Note(77, 3), Note(76)])).feasible)
        for style in (True, 'figured'):
            ordinary = progression(style).line('s', [Note(77, 2), Note(76, 2)])
            self.assertTrue(solve(ordinary).feasible)

    def test_cross_bar_search_and_revision(self):
        plan = figured().line('s', [Note([77, 79], 3, 'held'), Note([76, 79], 1, 'target')])
        result = solve(Plan.restore(plan.data), max_solutions=None)
        good, = result.candidates
        self.assertIn('suspension_resolution', {d['rule'] for d in result.record['deletions']})
        report = verify_plan(plan, good.score, good.harmony)
        self.assertEqual(report['status'], 'passed')
        self.assertEqual(report['harmony'][1]['outside'], [77])
        self.assertNotIn('suspension_lean', report['coverage']['unverified'])
        self.assertEqual({r['kind'] for r in report['part_writing'] if r['kind'].startswith('suspension_')},
                         {'suspension_preparation', 'suspension_hold', 'suspension_resolution', 'suspension_step'})
        selection = result.select(good)
        project = selection.commit()
        edit = selection.reopen(part='s', beats=(3, 4), fields=['pitch'])
        revised = solve(edit)
        candidate, = revised.candidates
        self.assertEqual(candidate.score, good.score)
        self.assertEqual(current(revised.select(candidate).commit(project))['score'], good.score)
        bad = deepcopy(good.score)
        bad['voices'][0][1]['pitch']['letter'] = 'G'
        full = verify_plan(edit, bad, good.harmony)
        self.assertEqual(recheck(edit, bad, good.harmony)['report'], full)
        self.assertIn('suspension_resolution', {r['kind'] for r in full['violations']})

    def test_inner_voice_whole_step(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={p: (40, 79) for p in 'satb'})
        plan = suspension(plan.progression([(2, 'V'), (1, 'I')], chorale='figured'), 't', slot=1)
        for part, left, right in [('s', 71, 72), ('a', 67, 64), ('b', 55, 48)]:
            plan = plan.line(part, [Note(left, 2), Note(right)])
        plan = plan.line('t', [Note(62, (5, 2)), Note([60, 62], (1, 2))])
        good, = solve(plan).candidates
        self.assertEqual(good.evidence['harmony'][1]['outside'], [62])
        self.assertEqual(good.score['voices'][2][1]['pitch']['letter'], 'C')

    def test_invalid_search_and_score(self):
        plan = figured()
        examples = [
            ('suspension_preparation', [Note(76, 3), Note(76)]),
            ('suspension_hold', [Note(79, 3), Note(76)]),
            ('suspension_hold', [Note(77, 2), Note(77), Note(76)]),
            ('suspension_hold', [Note(77, 2), Rest(), Note(76)]),
            ('suspension_resolution', [Note(77, 3), Rest()]),
            ('suspension_resolution', [Note(77, 4)]),
            ('suspension_resolution', [Note(77, 3), Note(79)]),
            ('suspension_resolution', [Note(77, 3), Note(72)]),
            ('suspension_resolution', [Note(77, 3), Note(75)]),
            ('suspension_step', [Note(77, 3), Note(dict(letter='F', alter=-1, octave=5))]),
        ]
        for kind, notes in examples:
            with self.subTest(kind=kind, notes=notes):
                self.assertFalse(solve(plan.line('s', notes)).feasible)
                raw = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                           parts={p: (40, 79) for p in 'satb'}).line('s', notes)
                for p, left, right in [('a', 71, 72), ('t', 62, 67), ('b', 55, 48)]:
                    raw = raw.line(p, [Note(left, 2), Note(right, 2)])
                score = solve(raw).candidates[0].score
                report = verify_plan(plan, score, ['V7', 'I'])
                self.assertIn(kind, {r['kind'] for r in report['violations']})

    def test_rhythm_and_chord_domains(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={'s': (76, 77), 'a': (67, 69), 't': (60, 60), 'b': (48, 53)})
        plan = suspension(base.progression([(2, ['I', 'IV']), (2, 'I')], chorale='figured'), 's', slot=1)
        self.assertEqual(list(suspension_spans(plan.data, 's')), [(0, 3), (3, 4)])
        self.assertEqual(list(suspension_spans(plan.data, 'a')), [(0, 2), (2, 4)])
        generated = plan.rhythm('s', [[3, 1]])
        good = solve(generated).candidates[0]
        self.assertEqual(good.harmony, ['IV', 'I'])
        self.assertEqual([e['pitch']['letter'] for e in good.score['voices'][0]], ['F', 'E'])
        for part, left, right in [('a', 69, 67), ('t', 60, 60), ('b', 53, 48)]:
            plan = plan.line(part, [Note(left, 2), Note(right, 2)])
        alternatives = plan.rhythm('s', [[2, 1, 1], [3, 1]])
        for source in (plan, alternatives):
            for propagate in (True, False):
                candidate, = solve(source, propagate=propagate, max_solutions=None).candidates
                self.assertEqual([e['duration'] for e in candidate.score['voices'][0]], [[3, 1], [1, 1]])
