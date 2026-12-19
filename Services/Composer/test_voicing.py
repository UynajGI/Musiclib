from fractions import Fraction
from itertools import pairwise
import unittest

from Services.Composer import Note, Plan, music_rule, solve as composer_solve, verify_plan
from Services.Composer.generator_check import midi
from Services.Composer import optimize_voicing as solve
from Services.Composer.voicing import voicing_options


def cadence(tenor_target):
    plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                parts={'s': (72, 79), 'a': (64, 71), 't': (55, 62), 'b': (43, 48)})
    plan = plan.progression([(1, 'V'), (1, 'I')], functional=False)
    plan = plan.line('s', [Note(74), Note(72)])
    plan = plan.line('a', [Note([67, 71]), Note([64, 67])])
    plan = plan.line('t', [Note([59]), Note([tenor_target])])
    return plan.line('b', [Note(43), Note(48)])


def motion(score):
    return sum(abs(midi(a) - midi(b)) for voice in score['voices'][1:-1] for a, b in pairwise(voice))


class FixedOuterVoicing(unittest.TestCase):
    def check_exhaustive(self, plan):
        data = plan.data
        data['rules'] = [music_rule(high + low, 'vertical', high, low, allowed=range(1, 128))
                         for high, low in pairwise(data['names'])]
        exhaustive = composer_solve(Plan.restore(data), order='left_to_right', max_solutions=None)
        self.assertEqual(exhaustive.record['stop'], 'exhausted')
        result = solve(plan, fixed_outer=('s', 'b'))
        self.assertEqual(result.feasible, exhaustive.feasible)
        options = list(voicing_options(plan, fixed_outer=('s', 'b'), limit=len(exhaustive.candidates) + 1))
        self.assertEqual([option.cost for option in options], sorted(motion(c.score) for c in exhaustive.candidates))
        if not result.feasible:
            self.assertIsNone(result.cost)
            self.assertIsNone(result.score)
            return result
        self.assertEqual(result.cost, min(motion(candidate.score) for candidate in exhaustive.candidates))
        self.assertEqual(result.cost, motion(result.score))
        self.assertEqual(result.evidence['status'], 'passed')
        self.assertEqual(verify_plan(plan, result.score, list(result.harmony))['status'], 'passed')
        for row in zip(*result.pitches, strict=True):
            self.assertTrue(all(high > low for high, low in pairwise(row)))
        return result

    def test_peer_resolution_and_deadline(self):
        from importlib.util import find_spec
        if not find_spec('musiclang') or not find_spec('resource'):
            self.skipTest('requires MusicLang and process memory statistics')
        from examples.composer_voicing_peer import compare, run
        reports = [run(engine, 0, 12) for engine in ('musiclib-dp', 'musiclang')]
        baseline = compare(reports, 0, 12)
        self.assertNotIn('resolved', baseline)
        result = compare(reports, 0, 12, budget_ms=10000)
        self.assertEqual(result['paired'], baseline['paired'])
        strict = result['resolved']
        self.assertEqual(strict['summary']['musiclib-dp']['passed'], 12)
        self.assertGreater(strict['summary']['musiclang']['violations']['resolution'], 0)
        self.assertLess(strict['both'], baseline['paired']['both'])
        self.assertEqual(strict['higher'], 0)
        boundary = reports[0]['rows'][0]
        boundary['elapsed_ns'] = 100000000
        self.assertTrue(compare(reports, 0, 12, budget_ms=100)['resolved']['pairs'][0]['musiclib-dp']['passed'])
        boundary['elapsed_ns'] += 1
        late = compare(reports, 0, 12, budget_ms=100)['resolved']['pairs'][0]['musiclib-dp']
        self.assertEqual(late, dict(passed=False, violations=['deadline'], cost=None))
        with self.assertRaisesRegex(ValueError, 'positive per-case budget'):
            compare(reports, 0, 12, budget_ms=0)

    def test_peer_candidate_budget(self):
        from importlib.util import find_spec
        if not find_spec('musiclang') or not find_spec('resource'):
            self.skipTest('requires MusicLang and process memory statistics')
        from examples.composer_voicing_peer import BUDGET_PAIRS, CANDIDATE_LIMIT, compare, run
        for reference, solver in BUDGET_PAIRS.items():
            with self.subTest(solver=solver):
                reports = [run(engine, 0, 12) for engine in (solver, reference)]
                result = compare(reports, 0, 12)
                paired = result['paired']
                self.assertEqual(paired['best'], paired['final'])
                self.assertGreater(paired['final']['both'], 0)
                self.assertEqual(paired['final']['higher'], 0)
                self.assertEqual(paired['candidate_limit'], CANDIDATE_LIMIT)
                self.assertEqual(paired['writable'], ['a.pitch', 't.pitch'])
                for p in result['pairs']:
                    self.assertLessEqual(p[solver]['candidates'], 1)
                    self.assertEqual(p[reference]['candidates'], CANDIDATE_LIMIT)
                    for engine in (solver, reference):
                        final = p[engine]['final']
                        if not final['passed']:
                            self.assertIsNone(p[engine]['first_feasible'])
                            self.assertIsNone(final['cost'])
                            continue
                        if solver == 'musiclib-complete':
                            self.assertEqual(final['complete_triads'], 8)
                        weight = 2 if solver == 'musiclib-weighted' else 0
                        self.assertEqual(final['cost'], final['inner_motion'] + weight * final['omitted_tones'])
                        self.assertLessEqual(final['cost'], p[engine]['first_feasible']['cost'])
                trace = reports[1]['rows'][0]['search']['candidates']
                trace[1][0][0] += 1
                with self.assertRaisesRegex(ValueError, 'fixed voice'):
                    compare(reports, 0, 12)
                trace.pop()
                with self.assertRaisesRegex(ValueError, 'candidate budget'):
                    compare(reports, 0, 12)
                with self.assertRaisesRegex(ValueError, 'matching objectives'):
                    compare(reports, 0, 12, budget_ms=250)

    def test_complete_chords_against_exhaustive(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'s': (74, 79), 'a': (64, 71), 't': (53, 62), 'b': (43, 48)})
        plan = plan.progression([(1, 'V7'), (1, 'I')], functional=False)
        plan = plan.line('s', [Note(74), Note(79)]).line('b', [Note(43), Note(48)])
        plan = plan.line('a', [Note([65, 71]), Note([64, 67])])
        plan = plan.line('t', [Note([53, 59]), Note([55, 60])])
        exhaustive = composer_solve(plan, max_solutions=None)
        self.assertEqual(exhaustive.record['stop'], 'exhausted')
        costs = []
        for candidate in exhaustive.candidates:
            rows = list(zip(*candidate.score['voices'], strict=True))
            if any(midi(high) <= midi(low) for row in rows for high, low in pairwise(row)):
                continue
            if all({midi(e) % 12 for e in row} == pcs for row, pcs in zip(rows, ({7, 11, 2, 5}, {0, 4, 7}), strict=True)):
                costs.append(motion(candidate.score))
        complete = solve(plan, fixed_outer=('s', 'b'), require_complete=True)
        self.assertTrue(costs)
        self.assertTrue(complete.feasible)
        self.assertEqual(complete.cost, min(costs))
        simple = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                      parts={'s': (72, 72), 'a': (60, 67), 't': (55, 64), 'b': (48, 48)})
        simple = simple.progression([(1, 'I')]).line('s', [Note(72)]).line('b', [Note(48)])
        result = solve(simple, fixed_outer=('s', 'b'), require_complete=True)
        self.assertEqual({row[0] % 12 for row in result.pitches}, {0, 4, 7})
        missing = simple.line('a', [Note(60)])
        self.assertTrue(solve(missing, fixed_outer=('s', 'b')).feasible)
        self.assertFalse(solve(missing, fixed_outer=('s', 'b'), require_complete=True).feasible)
        with self.assertRaises(ValueError):
            solve(simple, fixed_outer=('s', 'b'), require_complete=1)

    def test_omission_cost_against_exhaustive(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (60, 67), 't': (55, 59), 'b': (48, 48)})
        plan = plan.progression([(1, 'I')] * 3, functional=False)
        plan = plan.line('s', [Note(72)] * 3).line('b', [Note(48)] * 3)
        plan = plan.line('t', [Note(55)] * 3).line('a', [Note([60, 64]), Note(60), Note([60, 64])])
        exhaustive = composer_solve(plan, max_solutions=None)
        self.assertEqual(exhaustive.record['stop'], 'exhausted')
        self.assertEqual(len(exhaustive.candidates), 4)
        for weight in (0, 2, 4, 5):
            result = solve(plan, fixed_outer=('s', 'b'), omission_cost=weight)
            costs = []
            for candidate in exhaustive.candidates:
                missing = sum(midi(e) != 64 for e in candidate.score['voices'][1])
                costs.append(motion(candidate.score) + weight * missing)
            self.assertEqual(result.cost, min(costs))
            self.assertEqual(result.metrics['inner_motion'], motion(result.score))
            self.assertEqual(result.metrics['omitted_tones'], 1 if weight > 4 else 3)
        for invalid in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                solve(plan, fixed_outer=('s', 'b'), omission_cost=invalid)

    def test_options_against_exhaustive_with_ties_and_shared_suffixes(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (60, 67), 't': (55, 55), 'b': (48, 48)})
        plan = plan.progression([(1, 'I')] * 4, functional=False)
        plan = plan.line('s', [Note(72)] * 4).line('b', [Note(48)] * 4).line('t', [Note(55)] * 4)
        plan = plan.line('a', [Note([60, 64, 67])] * 3 + [Note(64)])
        exhaustive = composer_solve(plan, max_solutions=None)
        self.assertEqual(exhaustive.record['stop'], 'exhausted')
        self.assertEqual(len(exhaustive.candidates), 27)
        for weight in (0, 3, 5):
            args = dict(fixed_outer=('s', 'b'), omission_cost=weight)
            optimum = solve(plan, **args)
            expected = []
            for candidate in exhaustive.candidates:
                alto = tuple(midi(event) for event in candidate.score['voices'][1])
                cost = motion(candidate.score) + weight * sum(pitch != 64 for pitch in alto)
                expected.append((cost, alto[::-1]))
            expected.sort()
            for limit in (1, 2, 8, 30):
                with self.subTest(weight=weight, limit=limit):
                    options = list(voicing_options(plan, limit=limit, **args))
                    self.assertEqual(options[0], optimum)
                    self.assertEqual([(o.cost, o.pitches[1][::-1]) for o in options], expected[:limit])
                    self.assertTrue(all(o.evidence['status'] == 'passed' for o in options))
        complete = list(voicing_options(plan, fixed_outer=('s', 'b'), require_complete=True))
        self.assertEqual([o.pitches[1] for o in complete], [(64,) * 4])
        for limit in (0, -1, True, 1.5, None):
            with self.subTest(limit=limit), self.assertRaisesRegex(ValueError, 'limit'):
                list(voicing_options(plan, fixed_outer=('s', 'b'), limit=limit))

    def test_leading_tone(self):
        result = self.check_exhaustive(cadence(60))
        self.assertEqual(result.cost, 1)
        self.assertEqual(result.pitches, ((74, 72), (67, 67), (59, 60), (43, 48)))
        failed = self.check_exhaustive(cadence(55))
        self.assertEqual(failed.metrics['reason'], 'no_resolved_path')

    def test_seventh_resolution_and_variable_duration(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'s': (72, 79), 'a': (60, 69), 'b': (43, 48)})
        half = Fraction(1, 2)
        plan = plan.progression([(half, 'I'), (half, 'V7'), (1, 'I')])
        plan = plan.line('s', [Note(72, half), Note(74, half), Note(72)])
        plan = plan.line('b', [Note(48, half), Note(43, half), Note(48)])
        for target in ([60, 64, 67], [67]):
            with self.subTest(target=target):
                candidate = plan.line('a', [Note([60, 67], half), Note(65, half), Note(target)])
                result = self.check_exhaustive(candidate)
                self.assertEqual(result.feasible, 64 in target)
                if result.feasible:
                    self.assertEqual(result.pitches[1], (67, 65, 64))
                    self.assertEqual(result.cost, 3)

    def test_implicit_inner_domain_and_ties(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (16, 23), 'b': (12, 12)})
        plan = plan.progression([(1, 'I')]).line('s', [Note(72, id='top')]).line('b', [Note(12)])
        result = solve(plan, fixed_outer=('s', 'b'))
        self.assertEqual(result.pitches, ((72,), (16,), (12,)))
        self.assertEqual(result.cost, 0)
        self.assertEqual(result.score['voices'][0][0]['id'], 'top')
        self.assertNotIn('a', plan.data['lines'])
        self.assertEqual(result.pitches, self.check_exhaustive(plan.line('a', [Note()])).pitches)

    def test_score_matches_general_solver_across_barlines(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)],
                    parts={'s': (72, 72), 'a': (64, 64), 'b': (48, 48)})
        lengths = [1, 2, 1]
        plan = plan.progression([(n, 'I') for n in lengths], functional=False)
        plan = plan.line('s', [Note(dict(letter='B', alter=1, octave=4), n) for n in lengths])
        plan = plan.line('b', [Note(48, n, id=f'bass-{i}') for i, n in enumerate(lengths)])
        result = solve(plan, fixed_outer=('s', 'b'))
        explicit = plan.line('a', [Note([64], n) for n in lengths])
        expected = composer_solve(explicit, max_solutions=1).candidates[0].score
        self.assertEqual(result.score, expected)
        self.assertEqual([e['id'] for e in result.score['voices'][1]], ['g:a:0:0', 'g:a:0:1', 'g:a:1:0'])

    def test_rejects_crossing_unison_and_wrong_bass(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                    parts={'s': (67, 72), 'a': (60, 72), 'b': (48, 52)}).progression([(1, 'I')])
        plan = plan.line('s', [Note(67)])
        for alto, bass in ((72, 48), (67, 48), (64, 52)):
            with self.subTest(alto=alto, bass=bass):
                failed = self.check_exhaustive(plan.line('a', [Note(alto)]).line('b', [Note(bass)]))
                self.assertEqual(failed.metrics['reason'], 'empty_harmonic_domain')

    def test_minimum_motion_can_require_a_larger_first_step(self):
        plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (60, 67), 'b': (48, 48)})
        plan = plan.progression([(1, 'I')] * 3, functional=False)
        plan = plan.line('s', [Note(72)] * 3).line('b', [Note(48)] * 3)
        plan = plan.line('a', [Note(64), Note([60, 67]), Note(60)])
        result = self.check_exhaustive(plan)
        self.assertEqual(result.pitches[1], (64, 60, 60))
        self.assertEqual(result.cost, 4)

    def test_apply_selected_parts_then_edit_and_solve_whole_plan(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'extra': (76, 79), 'a': (64, 67), 't': (55, 55), 'b': (48, 48)})
        plan = plan.progression([(1, 'I'), (1, 'I')])
        top = Note(dict(letter='B', alter=1, octave=4), id='top')
        plan = plan.line('s', [top, Note(72)]).lock('s', ['pitch', 'duration'])
        plan = plan.line('b', [Note(48)] * 2).line('a', [Note([64, 67], id='alto'), Note()])
        plan = plan.rhythm('extra', [[1, 1]]).require(music_rule('high', 'pitch', 'extra', allowed=[79]))
        original = plan.raw
        parts = ('s', 'a', 't', 'b')
        result = solve(plan, fixed_outer=('s', 'b'), parts=parts, require_complete=True)
        self.assertTrue(result.feasible)
        self.assertEqual(result.parts, parts)
        self.assertEqual(result.metrics['scope'], 'selected_parts')
        pinned = result.apply_to(plan)
        self.assertEqual(pinned, result.apply_to(pinned))
        self.assertEqual(pinned.data['lines']['a'][0]['id'], 'alto')
        self.assertEqual(pinned.data['lines']['s'], plan.data['lines']['s'])
        self.assertEqual(pinned.data['lines']['b'], plan.data['lines']['b'])
        self.assertEqual({**pinned.data, 'lines': plan.data['lines']}, plan.data)
        edited = pinned.tempo(120)
        whole = composer_solve(edited, max_solutions=None)
        self.assertEqual(whole.record['stop'], 'exhausted')
        self.assertEqual(len(whole.candidates), 1)
        candidate = whole.candidates[0]
        voices = dict(zip(edited.data['names'], candidate.score['voices'], strict=True))
        self.assertEqual([voices[name] for name in parts], result.score['voices'])
        self.assertEqual([midi(event) for event in voices['extra']], [79, 79])
        self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')
        self.assertEqual(plan.raw, original)

    def test_project_rules_can_reject_a_locally_feasible_voicing(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (64, 67), 'b': (48, 48)})
        plan = plan.progression([(1, 'I')]).line('s', [Note(72)]).line('b', [Note(48)])
        plan = plan.require(music_rule('alto', 'pitch', 'a', allowed=[67]))
        result = solve(plan, fixed_outer=('s', 'b'), parts=('s', 'a', 'b'))
        self.assertEqual(result.pitches[1], (64,))
        self.assertTrue(composer_solve(plan).feasible)
        self.assertFalse(composer_solve(result.apply_to(plan)).feasible)
        self.assertNotIn('a', plan.data['lines'])

    def test_later_option_satisfies_project_rule(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                    parts={'s': (72, 72), 'a': (64, 67), 't': (55, 55), 'b': (48, 48)})
        plan = plan.progression([(1, 'I')]).line('s', [Note(72)]).line('b', [Note(48)])
        plan = plan.require(music_rule('alto', 'pitch', 'a', allowed=[67]))
        args = dict(fixed_outer=('s', 'b'), parts=('s', 'a', 't', 'b'), omission_cost=3)
        options = voicing_options(plan, **args)
        first = next(options)
        self.assertEqual(first, solve(plan, **args))
        self.assertEqual(first.cost, 0)
        self.assertFalse(composer_solve(first.apply_to(plan)).feasible)
        second = next(options)
        self.assertEqual(second.cost, 3)
        self.assertEqual(second.metrics['status'], 'alternative')
        candidate = composer_solve(second.apply_to(plan)).candidates[0]
        self.assertEqual(midi(candidate.score['voices'][1][0]), 67)
        self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')
        self.assertEqual(list(options), [])
        self.assertNotIn('a', plan.data['lines'])

    def test_apply_rejects_material_and_harmony_conflicts(self):
        result = solve(cadence(60), fixed_outer=('s', 'b'))
        target = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                      parts={'s': (72, 79), 'a': (64, 71), 't': (55, 62), 'b': (43, 48)})
        slots = [(1, 'V'), (1, 'I')]
        target = target.progression(slots)
        half = Fraction(1, 2)
        cases = [target.line('s', [Note(79), Note(72)]), target.line('a', [Note([71]), Note()]),
                 target.line('t', [Note(None, half), Note(None, 3 * half)]), target.rhythm('a', [[2]]),
                 target.progression([(1, 'V7'), (1, 'I')]), target.progression(slots, keys={'A': 'G major'}),
                 target.progression([(half, 'V'), (3 * half, 'I')]), target.progression([(1, ['V', 'V7']), (1, 'I')])]
        for case in cases:
            original = case.raw
            with self.subTest(case=case), self.assertRaises(ValueError):
                result.apply_to(case)
            self.assertEqual(case.raw, original)
        failed = solve(cadence(55), fixed_outer=('s', 'b'))
        with self.assertRaisesRegex(ValueError, 'infeasible'):
            failed.apply_to(target)
        self.assertTrue(composer_solve(result.apply_to(target)).feasible)

    def test_rejects_unsupported_inputs(self):
        plan = cadence(60)
        for parts in (('s', 'b'), ('s', 'a', 'a', 'b'), ('s', 'unknown', 'b')):
            with self.subTest(parts=parts), self.assertRaisesRegex(ValueError, 'distinct harmonic parts'):
                solve(plan, fixed_outer=('s', 'b'), parts=parts)
        with self.assertRaisesRegex(ValueError, 'plain fixed-outer-voice plan'):
            solve(plan, fixed_outer=('a', 'b'))
        data = plan.data
        del data['lines']['s']
        ambiguous = Plan.restore(data).line('s', [Note([74, 79]), Note(72)])
        with self.assertRaisesRegex(ValueError, 'fixed to one pitch'):
            solve(ambiguous, fixed_outer=('s', 'b'))
        with self.assertRaisesRegex(ValueError, 'one fixed chord'):
            solve(plan.progression([(1, ['V', 'V7']), (1, 'I')]), fixed_outer=('s', 'b'))
        with self.assertRaisesRegex(ValueError, 'additional constraints'):
            solve(plan.progression([(1, 'V'), (1, 'I')], chorale=True), fixed_outer=('s', 'b'))
