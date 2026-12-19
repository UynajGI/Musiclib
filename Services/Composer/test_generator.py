from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest
import wave

from Services.Composer import (
    Grammar, Note, Plan, Rest, acceptance, bass_on_root, build_score, candidate_function,
    check_coverage, current, empty_spec, extract_pattern,
    generator_certificate, generator_example, harmony_at, in_scale, learn_style, native_audio,
    new_project, parallel_perfect_rule, recheck, release, reopen, search_domain, seq, sim,
    solve, transform, verify, verify_plan, windows,
)
from Services.Composer import composer as c


def keys(row, voice=0):
    return tuple(c._midi_pitch(e['pitch']) if e['pitch'] else None for e in row.score['voices'][voice])


def rules():
    yield parallel_perfect_rule('palestrina'), None
    yield parallel_perfect_rule('chorale'), Fraction(3)
    yield dict(parallel_perfect_rule('chorale'), weight=[1, 3]), Fraction(1, 3)


def inner_plan(rule, values, upper=76):
    plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)],
                parts={p: (0, 127) for p in 'SATB'}, rules=[rule])
    for name, line in zip('SATB', ((upper, 76), (54, values), (47, 52), (36, 36))):
        plan = plan.line(name, [Note(k) for k in line])
    return plan


class TimeAndSearch(unittest.TestCase):
    def test_fixed_score_and_open_pitch(self):
        score = build_score([[dict(id='flat', pitch=dict(letter='D', alter=-1, octave=4), duration=[1, 3],
                                   source={'kind': 'input'}, velocity=70),
                              dict(id='pause', pitch=None, duration=[2, 3]), 62]])
        fixed = solve(Plan.from_score(score))
        self.assertEqual(fixed.candidates[0].score, score)
        self.assertEqual(current(fixed.select(fixed.candidates[0]).commit())['score'], score)
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'lead': (60, 61)})
        result = solve(plan.line('lead', seq(Note(id='open'), Rest(id='rest'))), max_solutions=None)
        self.assertEqual({keys(x) for x in result.candidates}, {(60, None), (61, None)})
        for x in result.candidates:
            self.assertIn('p:open', x.assignment)
            self.assertNotIn('p:rest', x.assignment)
        with self.assertRaisesRegex(ValueError, 'exact fit'):
            plan.line('lead', [Note(60)])

    def test_diverse_candidates_by_part_and_window(self):
        from Services.Composer import diverse_candidates, music_rule
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 61), 'y': (48, 49)})
        plan = plan.line('x', [Note(), Note()]).line('y', [Note(duration=2)])
        plan = plan.prefer(music_rule('upper', 'pitch', 'x', allowed=[61]), 1)
        result = solve(plan, max_solutions=None)
        before = list(result.candidates)
        a, b = diverse_candidates(result, limit=4, parts=['x'], min_changes=2)
        self.assertEqual([keys(a), keys(b)], [(61, 61), (60, 60)])
        self.assertEqual(result.candidates, before)
        self.assertEqual(current(result.select(b).commit())['score'], b.score)
        chosen = diverse_candidates(result, limit=8, parts=['x'], beats=(0, 1))
        self.assertEqual([keys(r)[0] for r in chosen], [61, 60])
        held = diverse_candidates(result, limit=8, parts=['y'], beats=('1/2', 1))
        self.assertEqual({keys(r, 1) for r in held}, {(48,), (49,)})
        wider = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'lead': (60, 63)})
        wider = wider.line('lead', [Note(), Note()]).prefer(music_rule('preferred', 'pitch', 'lead', allowed=[61]), 1)
        candidates = solve(wider, max_solutions=None)
        chosen = diverse_candidates(candidates, limit=4, parts=['lead'], min_changes=2)
        self.assertEqual(keys(chosen[0]), (61, 61))
        self.assertEqual(len(chosen), 4)
        for left, right in product(chosen, chosen):
            if left is right:
                continue
            self.assertGreaterEqual(sum(a != b for a, b in zip(keys(left), keys(right), strict=True)), 2)
        for options in (dict(parts=[]), dict(parts=['x', 'x']), dict(parts=['bad']),
                        dict(beats=(1, 1)), dict(min_changes=False)):
            with self.assertRaises(ValueError):
                diverse_candidates(result, limit=2, **options)

    def test_diverse_rhythms_and_rests(self):
        from Services.Composer import diverse_candidates
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        plan = plan.rhythm_map('x', [[[2], [1, 1], [Note(60), Rest()]]])
        result = solve(plan, max_solutions=None)
        chosen = diverse_candidates(result, limit=10)
        self.assertEqual({keys(r) for r in chosen}, {(60,), (60, 60), (60, None)})
        self.assertEqual(len(diverse_candidates(result, limit=10, min_changes=2)), 2)

    def test_half_open_windows(self):
        for length in (1, 2):
            a, b = sim(seq(Note(64, length)), seq(Rest(), Note(48)), fit='pad')
            plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'a': (60, 67), 'b': (45, 50)})
            row = solve(plan.line('a', a).line('b', b)).candidates[0]
            frames = windows(row.score)
            self.assertEqual(frames, row.evidence['windows'])
            self.assertEqual([(w['start'], w['end'], w['pairs']) for w in frames if w['pairs']],
                             [] if length == 1 else [([1, 1], [2, 1], [[0, 1]])])

    def test_retimed_score_recomputes_all_projections(self):
        from Services.Composer import performance_clock
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 74), 'y': (48, 62)})
        plan = plan.line('x', [Note(67), Note(69)]).line('y', [Note(60), Note(62)])
        row, = solve(plan).candidates
        score = deepcopy(row.score)
        self.assertTrue(row.evidence['parallels'])
        score['voices'][1][0]['duration'] = [2, 3]
        score['voices'][1][1]['duration'] = [4, 3]
        report = verify_plan(plan, score, row.harmony)
        self.assertEqual(report['windows'], windows(score))
        self.assertEqual(report['performance'], performance_clock(score, plan.data['bpm']))
        self.assertEqual(report['parallels'], [])
        self.assertEqual(len(report['windows']), 3)
        score['voices'][0][0]['id'] = score['voices'][1][0]['id']
        with self.assertRaisesRegex(ValueError, 'duplicate event id'):
            verify_plan(plan, score, row.harmony)

    def test_two_bars_and_locked_fifth(self):
        for rule, weight in rules():
            plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                        parts={'lead': (60, 79), 'bass': (48, 60)}, rules=[rule])
            plan = plan.harmony(['V', 'I']).require(harmony_at([0, 1]) == ['V', 'I'])
            plan = plan.line('bass', [Note(55, 2), Note(60, 2)]).require(bass_on_root())
            plan = plan.require(Grammar.bar(2, [(1, 'C(1) A(1/2) C(1/2)')]), section='A')
            plan = plan.require(Grammar.bar(2, [(1, 'C(2)')]), section='B')
            opening = [Note(67), Note([72, 75], (1, 2)), Note(74, (1, 2))]
            result = solve(plan.line('lead', opening + [Note([76, 79], 2)]), max_solutions=None)
            expected = {(67, 72, 74, 76): 0}
            if weight is not None:
                expected[67, 72, 74, 79] = weight
            self.assertEqual({keys(x): x.cost for x in result.candidates}, expected)
            if weight is None:
                locked = plan.line('lead', opening + [Note(79, 2)]).lock('lead', ['pitch'])
                conflict = solve(locked)
                self.assertFalse(conflict.feasible)
                reason = next(r for r in conflict.record['deletions'] if r['rule'] == 'parallel-perfect')
                self.assertEqual((reason['start'], reason['parts']), ([2, 1], ['lead', 'bass']))
                self.assertEqual(tuple(reason['quality']), (4, 7))
                self.assertEqual(len(reason['events']), 4)
                self.assertEqual(reason['locks'], {'lead': ['pitch']})

    def test_r003_nine_cases(self):
        values = [59, 60, 62]
        scores = [build_score([[76, 76], [54, k], [47, 52], [36, 36]]) for k in values]
        for rule, weight in rules():
            spec = empty_spec(rules=[rule])
            for case, size, limit in [('prefix', 3, 1), ('full', 3, None), ('singleton', 1, None)]:
                reference = search_domain(spec, scores[:size], limit=limit)
                plan = inner_plan(rule, values[:size])
                for order in ('left_to_right', 'smallest_domain'):
                    with self.subTest(case=case, weight=weight, order=order):
                        result = solve(plan, order=order, max_solutions=None, propagate=limit is None,
                                       max_nodes=2 if limit else 100)
                        self.assertEqual(result.record['status'], reference['status'])
                        self.assertEqual(result.feasible, reference['feasible'])
                        self.assertEqual(bool(result.record['unexplored']), case == 'prefix')
                        self.assertEqual({keys(x, 1)[1]: x.cost for x in result.candidates},
                                         {values[r['index']]: Fraction(*r['exact_cost'])
                                          for r in reference['rows'] if not r['violations']})
                        self.assertEqual({keys(x, 1)[1] for x in result.best_explored},
                                         {values[i] for i in reference['best_explored']})
                        if case == 'prefix':
                            self.assertEqual(len(result.record['complete']), 1)
                            self.assertEqual(result.record['complete'][0]['cost'], reference['rows'][0]['exact_cost'])
                        if case == 'full':
                            self.assertEqual({keys(x, 1)[1] for x in result.best_explored}, {60, 62})
                        elif weight is not None:
                            self.assertEqual(result.candidates[0].cost, weight)
            hit = verify_plan(inner_plan(rule, values), scores[0], ['I', 'I'])['parallels']
            self.assertEqual(len(hit), 1)
            self.assertEqual((hit[0]['voices'], hit[0]['events'], hit[0]['start']), ([1, 2], [0, 0, 1, 1], [1, 1]))
            proof = generator_certificate(inner_plan(rule, values), scores[0], ['I', 'I'])
            self.assertEqual(proof['program'], 'failed' if weight is None else 'passed')
            self.assertEqual(sum(x.startswith('pair_') for x in proof['expected']), 6)
            self.assertIn('pair_2_1.accepted = ' + str(weight is not None).lower(), proof['source'])
            self.assertIn('pair_2_1.findings.map Violation.toFinding = [⟨NNRat.divNat 1 1, some 1, some 1⟩]', proof['source'])
            if weight == Fraction(1, 3):
                self.assertIn('pair_2_1.softPenalty * 3 = 1 * costDenominator', proof['source'])

    def test_propagation_and_variable_orders_against_enumeration(self):
        upper, inner = [76, 77, 78], [59, 60]
        pairs = list(product(upper, inner))
        domain = [build_score([[k, 76], [54, v], [47, 52], [36, 36]]) for k, v in pairs]
        for rule, weight in rules():
            ref = search_domain(empty_spec(rules=[rule]), domain)
            plan = inner_plan(rule, inner, upper)
            first = set()
            for order, propagate in product(('smallest_domain', 'left_to_right'), (False, True)):
                result = solve(plan, order=order, max_solutions=None, propagate=propagate)
                if not propagate:
                    first.add(result.record['branches'][0]['variable'])
                self.assertEqual({(keys(x)[0], keys(x, 1)[1]): x.cost for x in result.candidates},
                                 {pairs[r['index']]: Fraction(*r['exact_cost']) for r in ref['rows'] if not r['violations']})
                self.assertEqual({(keys(x)[0], keys(x, 1)[1]) for x in result.best_explored},
                                 {pairs[i] for i in ref['best_explored']})
            self.assertEqual(len(first), 2)


class Composition(unittest.TestCase):
    def test_eight_bars_and_accompaniment(self):
        form, free = generator_example.plans()
        first, second = generator_example.melodies(free, 17)
        a, b = keys(first.candidate), keys(second.candidate)
        self.assertGreaterEqual(sum(x != y for x, y in zip(a, b, strict=True)), len(a) // 2)
        for selection in (first, second):
            result, row = selection.result, selection.candidate
            pitches = keys(row)
            self.assertGreaterEqual(len(set(pitches)), 5)
            self.assertLessEqual(max(pitches.count(p) for p in pitches), len(pitches) // 2)
            version = current(selection.commit())
            self.assertEqual(version['score']['voices'], row.score['voices'])
            self.assertEqual(version['spec']['generator']['record'], result.record)
            self.assertEqual(row.harmony[-2:], ['V', 'I'])
            self.assertEqual(row.evidence['totals'], [[32, 1], [32, 1]])
            self.assertTrue(row.evidence['returns'][0]['valid'])
            self.assertEqual(verify(version['score'], version['spec'])['status'], 'passed')
        repeated = generator_example.run(first.result.record['seed'])
        self.assertEqual(current(repeated)['score'], first.candidate.score)
        project, _, _ = generator_example.revise_bass(form, first.candidate, 17)
        old, new = [version['score']['voices'] for version in project['versions']]
        self.assertEqual(old[0], first.candidate.score['voices'][0])
        self.assertEqual(new[0], old[0])
        self.assertNotEqual(old[1], first.candidate.score['voices'][1])
        changes = {i for i, (x, y) in enumerate(zip(old[1], new[1], strict=True)) if x['pitch'] != y['pitch']}
        self.assertTrue(changes and changes <= {4, 5})
        self.assertEqual(old[1][:4] + old[1][6:], new[1][:4] + new[1][6:])
        self.assertTrue({'first_feasible_s', 'elapsed_s', 'nodes', 'complete', 'peak_bytes', 'deleted',
                         'budget_exhaustions', 'local_check_s'} <= result.metrics.keys())

    def test_external_program_other_key_meter_length(self):
        code = '''from Services.Composer import Plan, solve, in_scale, final_degree, chord_tone_on_downbeat

def run(seed):
    plan = Plan(key='D major', meter=(3, 4), sections=[('A', 3)], parts={'reed': (62, 69)})
    plan = plan.rhythm('reed', [(1, 1, 1)]).require(in_scale('reed'))
    plan = plan.require(chord_tone_on_downbeat('reed')).require(final_degree('reed', 1))
    result = solve(plan, seed=seed, max_solutions=2)
    return result.select(result.best_explored[0]).commit()
'''
        with tempfile.TemporaryDirectory() as tmp:
            caller, archive = Path(tmp) / 'piece.py', Path(tmp) / 'piece.zip'
            caller.write_text(code, encoding='utf-8')
            import runpy
            project = runpy.run_path(str(caller))['run'](seed=21)
            version = current(project)
            self.assertNotIn('family', version['spec'])
            self.assertEqual(version['spec']['generator']['evidence']['totals'], [[9, 1]])
            self.assertEqual(len(version['score']['voices'][0]), 9)
            release.package(project, archive, inputs={'seed': 21}, program=caller)
            self.assertEqual(release.replay(archive, None)['status'], 'package-integrity-passed')
            self.assertEqual(release.rerun(archive, trusted_program=caller)['status'], 'program-rerun-passed')

    def test_grammar_constraints_and_diagnostics(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'lead': (60, 62)})
        g = Grammar(2, {'bar': [(3, 'unit unit'), (2, 'X(2)')], 'unit': [(1, 'C(1)')]})
        self.assertEqual([r['probability'] for r in g.expand()], [[3, 5], [2, 5]])
        self.assertEqual({keys(x) for x in solve(plan.require(g), max_solutions=None).candidates},
                         {(60, 60), (60,), (61,), (62,)})
        chord = Grammar.bar(2, [(1, 'C(2)')])
        self.assertEqual({keys(x) for x in solve(plan.propose('lead', chord)).candidates}, {(60,), (61,), (62,)})
        self.assertEqual([keys(x) for x in solve(plan.require(chord)).candidates], [(60,)])
        changed = build_score([[dict(pitch=62, duration=[2, 1])]])
        self.assertIn('grammar', {x['kind'] for x in verify_plan(plan.require(chord), changed, ['I'])['violations']})
        for body, diagnostic in [('X(1)', 'length'), ('A(1) R(1)', 'approach_without_target'), ('bar', 'depth')]:
            with self.assertRaisesRegex(ValueError, diagnostic):
                solve(plan.require(Grammar.bar(2, [(1, body)])))
        with self.assertRaisesRegex(ValueError, 'length mismatch'):
            plan.rhythm('lead', [(1,)])

    def test_pattern_transposition_and_suggestions(self):
        source = build_score([[60, None, 64, 67]])
        pattern = extract_pattern(source, key='C major', harmony=['I'], width=4)
        plan = Plan(key='D major', meter=(4, 4), sections=[('A', 1)], parts={'lead': (62, 71)})
        moved = solve(plan.line('lead', pattern)).candidates[0]
        explicit = transform(seq(Note(60), Rest(), Note(64), Note(67)), transpose=2)
        self.assertEqual(keys(moved), keys(solve(plan.line('lead', explicit)).candidates[0]))
        self.assertEqual(keys(moved), (62, None, 66, 69))
        rhythm = plan.rhythm('lead', [(1, (1, 2), (1, 2), 2)])
        def suggest(state, variable):
            with self.assertRaises(TypeError):
                state['domains'][variable] = ()
            return [999, 71, 71]
        result = solve(rhythm, suggest=suggest, max_solutions=2)
        self.assertEqual(keys(result.candidates[0]), (71,) * 4)
        ordered = result.record['responses'][0]['order']
        self.assertEqual(ordered[0], 71)
        self.assertEqual(sorted(ordered), list(range(62, 72)))
        for x in result.candidates:
            self.assertEqual([e['duration'] for e in x.score['voices'][0]], [[1, 1], [1, 2], [1, 2], [2, 1]])
        response = candidate_function(rhythm, suggest=suggest)(dict(seed=1, budget=dict(width=1, timeout_ms=30000)))
        self.assertEqual(response['patch']['score'], result.candidates[0].score)
        self.assertEqual(response['evidence']['status'], 'passed')

    def test_distribution_preserves_feasibility(self):
        source = build_score([[62] * 60])
        model = learn_style(source, license='CC0', version='sample-1')
        self.assertEqual((model['license'], model['version'], model['counts'], model['observations'], model['score_sha256']),
                         ('CC0', 'sample-1', {'2': 60}, 60, c.digest(source)))
        with self.assertRaisesRegex(ValueError, 'license'):
            learn_style(source, license='', version='sample-1')
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'lead': (60, 62)}).require(in_scale('lead'))
        for enabled in (False, True):
            weighted = plan.style(model, enabled=enabled)
            first = []
            for seed in range(16):
                result = solve(weighted, seed=seed, max_solutions=None)
                self.assertEqual({keys(x) for x in result.candidates}, {(60,), (62,)})
                self.assertEqual(result.metrics['deleted']['scale'], 1)
                first.append(keys(result.candidates[0]))
            if enabled:
                self.assertGreater(first.count((62,)), 8)
            else:
                self.assertEqual(first, [(60,)] * 16)


class Revisions(unittest.TestCase):
    def setUp(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1), ('C', 1)],
                    parts={'lead': (60, 62), 'bass': (48, 49)})
        plan = plan.rhythm('lead', [(2,), (1, 1)]).share('lead', source='A', target='C', fields=['theme'])
        result = solve(plan, max_solutions=1, suggest=lambda state, var: sorted(state['domains'][var]))
        self.parent = result.select(result.candidates[0])
        self.project = self.parent.commit()
        self.original = deepcopy(current(self.project))

    def revision(self, plan, predicate):
        result = solve(plan, max_solutions=None)
        changed = next(x for x in result.candidates if predicate(x))
        self.assertEqual(recheck(plan, changed.score, changed.harmony)['report'],
                         verify_plan(plan, changed.score, changed.harmony))
        self.assertEqual(result.record['dependencies']['parent'], self.original['spec']['generator']['identity'])
        self.assertGreater(result.metrics['local_check_s'], 0)
        selection = result.select(changed)
        selection.commit(self.project)
        self.assertEqual(current(self.project, 'v1'), self.original)
        self.assertEqual(current(self.project)['parent'], 'v1')
        self.assertEqual(c.verify_incremental(self.original, changed.score, current(self.project)['spec'])['report'],
                         verify(changed.score, current(self.project)['spec']))
        return changed

    def test_bass_and_stale_parent(self):
        plan = self.parent.reopen(part='bass', beats=(2, 4), fields=['pitch'])
        old = self.original['score']['voices']
        changed = self.revision(plan, lambda x: keys(x, 1)[1] == 49)
        lead, bass = changed.score['voices']
        self.assertEqual(lead, old[0])
        self.assertEqual(bass[::2], old[1][::2])
        stale = solve(plan)
        with self.assertRaisesRegex(ValueError, 'stale parent'):
            stale.select(stale.candidates[0]).commit(self.project)
        tampered = deepcopy(changed.score)
        tampered['voices'][1][0]['pitch'] = bass[1]['pitch']
        self.assertIn('edit_lock', {x['kind'] for x in verify_plan(plan, tampered, changed.harmony)['violations']})
        self.assertEqual(len(self.project['versions']), 2)

    def test_stale_identity_with_identical_score(self):
        plan = self.parent.reopen(part='bass', beats=(2, 4), fields=['pitch'])
        first = solve(plan)
        unchanged = next(x for x in first.candidates if x.score == self.original['score'])
        first.select(unchanged).commit(self.project)
        self.assertEqual(current(self.project)['score'], self.original['score'])
        with self.assertRaisesRegex(ValueError, 'stale parent version'):
            first.select(first.candidates[-1]).commit(self.project)

    def test_rhythm_window(self):
        plan = self.parent.reopen(part='lead', beats=(2, 4), fields=['rhythm'])
        changed = self.revision(plan, lambda x: len(keys(x)) == 4)
        old = self.original['score']['voices']
        lead, bass = changed.score['voices']
        self.assertEqual((lead[0], lead[-1], bass), (old[0][0], old[0][-1], old[1]))
        self.assertEqual([e['duration'] for e in lead], [[2, 1], [1, 1], [1, 1], [2, 1]])

    def test_remote_theme_dependency(self):
        a = self.parent.reopen(part='lead', beats=(0, 2), fields=['pitch'])
        locked = solve(a, max_solutions=None)
        self.assertEqual([keys(x) for x in locked.candidates], [(60, 60, 60)])
        both = reopen(a, part='lead', beats=(4, 6), fields=['pitch'])
        changed = self.revision(both, lambda x: keys(x)[0] == 62)
        self.assertEqual(keys(changed), (62, 60, 62))
        self.assertEqual(changed.score['voices'][1], self.original['score']['voices'][1])
        self.assertEqual(changed.score['voices'][0][1], self.original['score']['voices'][0][1])
        self.assertTrue(changed.evidence['returns'][0]['valid'])

    def test_segmented_order_uses_smallest_domain_in_first_open_section(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 2), ('B', 1)], parts={'lead': (60, 63)})
        plan = plan.line('lead', [Note([60, 61, 62, 63], id='a1'), Note([60, 61, 62], id='a2'),
                                  Note([60, 61], id='b1')])
        for order, first in [('left_to_right', 'a1'), ('smallest_domain', 'b1'), ('segmented', 'a2')]:
            result = solve(plan, order=order, max_solutions=None)
            self.assertEqual(result.record['branches'][0]['variable'], 'p:' + first)
            self.assertEqual({keys(row) for row in result.candidates}, set(product(range(60, 64), range(60, 63), range(60, 62))))

    def test_segmented_backtrack_across_parallel_fifth(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)],
                    parts={'lead': (60, 96), 'bass': (48, 76)}, rules=[parallel_perfect_rule('palestrina')])
        plan = plan.line('lead', [Note([67, 69], id='source'), Note([81, 93], id='target')])
        plan = plan.line('bass', [Note(60), Note([62, 74])])
        result = solve(plan, order='segmented', max_solutions=None)
        boundaries = result.record['section_boundaries']
        self.assertEqual([x['events']['source']['pitches'] for x in boundaries], [[67], [69]])
        self.assertEqual(boundaries[0]['pending'][0]['rule'], 'parallel-perfect')
        self.assertEqual(boundaries[0]['pending'][0]['domains']['p:target'], [81, 93])
        self.assertTrue(any(x['rule'] == 'parallel-perfect' for x in result.record['deletions']))
        self.assertEqual({(keys(x), keys(x, 1)) for x in result.candidates},
                         {((69, hi), (60, lo)) for hi, lo in product([81, 93], [62, 74])})

    def test_segmented_long_form(self):
        sections = [(f's{i}', 8) for i in range(8)]
        plan = Plan(key='G major', meter=(4, 4), sections=sections, parts={'lead': (67, 69), 'bass': (43, 43)})
        plan = plan.share('lead', source='s0', target='s7', fields=['theme'])
        result = solve(plan, order='segmented', max_nodes=200, max_solutions=1)
        row = result.candidates[0]
        self.assertEqual(row.evidence, verify_plan(plan, row.score, row.harmony))
        self.assertEqual(row.evidence['totals'], [[256, 1], [256, 1]])
        self.assertEqual(keys(row)[:8], keys(row)[-8:])
        transitions = result.record['section_boundaries']
        self.assertEqual([x['section'] for x in transitions], [f's{i}' for i in range(1, 8)])
        self.assertTrue(all(x['shares'] == plan.data['shares'] for x in transitions))
        self.assertEqual([s['start'] for s in row.evidence['form']], [[32 * i, 1] for i in range(8)])
        for s in row.evidence['form'][1:]:
            self.assertEqual([len(ids) for ids in s['connections'].values()], [2, 2])
        self.assertEqual(result.record['status'], 'budget_exhausted')
        self.assertEqual(result.record['stop'], 'max_solutions')
        self.assertTrue(result.record['unexplored'])

    def test_exchange_and_audio_clock(self):
        score = build_score([[dict(pitch=60, duration=[1, 2], velocity=75), dict(pitch=67, duration=[3, 2], velocity=82)]])
        plan = Plan.from_score(score).tempo(120)
        result = solve(plan)
        row = result.candidates[0]
        version = current(result.select(row).commit())
        clock = row.evidence['performance']
        self.assertEqual([(x['start'], x['stop']) for x in clock], [([0, 1], [1, 4]), ([1, 4], [1, 1])])
        for fmt in ('musicxml', 'midi'):
            decoded = c.decode_score(c.export_version(version, fmt), fmt)
            self.assertEqual([(a / 2, b / 2) for a, b, _ in c._time_voice(decoded['voices'][0])],
                             [(Fraction(*e['start']), Fraction(*e['stop'])) for e in clock])
        wrong = deepcopy(clock)
        wrong[0]['stop'] = [1, 3]
        self.assertIn('performance', {x['kind'] for x in verify_plan(plan, score, row.harmony, performance=wrong)['violations']})
        with tempfile.TemporaryDirectory() as tmp:
            rule = dict(tonic=60, degree_set=[0, 7], ratios=[[1, 1], [3, 2]])
            audio = native_audio.native_mode(version, Path(tmp), 120, rule)
            with wave.open(str(Path(tmp) / audio['mix']), 'rb') as wav:
                rate = wav.getframerate()
                self.assertEqual(wav.getnframes(), rate)
                self.assertEqual([(x['start'], x['end']) for x in audio['pitches']],
                                 [(rate * Fraction(*x['start']), rate * Fraction(*x['stop'])) for x in clock])


class Evidence(unittest.TestCase):
    def setUp(self):
        self.plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                         parts={'lead': (60, 72), 'bass': (48, 55)})
        self.plan = self.plan.require(bass_on_root()).share('lead', source='A', target='B', fields=['theme'], transpose=2)
        self.score = build_score([[60, 64, 62, 66], [dict(pitch=48, duration=[2, 1]), dict(pitch=48, duration=[2, 1])]])
        self.harmony = ['I', 'I']

    def test_projection_checks(self):
        good = generator_certificate(self.plan, self.score, self.harmony)
        self.assertEqual(good['program'], 'passed')
        self.assertEqual(good['scope']['projected'], ['range', 'root_schedule'])
        self.assertIn('actual_bass', good['scope']['score'])
        self.assertIn('root_1_checked', good['expected'])
        self.assertIn('return:0', good['scope']['score'])
        cases = [('form', 'form_length', 0, 1, 'duration', [1, 2]),
                 ('allocation', 'range', 0, 1, 'pitch', c._pitch_from_midi(73)),
                 ('return_0', 'return', 0, 2, 'pitch', c._pitch_from_midi(63)),
                 ('bass', 'actual_bass', 1, 1, 'pitch', c._pitch_from_midi(50))]
        for name, issue, vi, i, field, value in cases:
            with self.subTest(name=name):
                broken = deepcopy(self.score)
                broken['voices'][vi][i][field] = value
                self.assertIn(issue, {r['kind'] for r in verify_plan(self.plan, broken, self.harmony)['violations']})
                bad = generator_certificate(self.plan, broken, self.harmony)
                self.assertEqual(bad['program'], 'failed')
                for proof, outcome in ((good, 'true'), (bad, 'false')):
                    body = proof['source'].split(f'theorem {name}_checked :', 1)[1].split(':= by decide', 1)[0]
                    self.assertTrue(body.strip().endswith('= ' + outcome))
        for name in good['expected']:
            with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                check_coverage(self.plan, good['source'].replace('theorem ' + name, 'theorem removed'))

    def test_root_onsets_downbeats_and_legacy_replay(self):
        from Services.Composer.generator_proof import _certificate, replay_generator
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)],
                    parts={'lead': (60, 72), 'bass': (43, 55)}).require(bass_on_root())
        score = build_score([[60, 64, 67, 71], [48, 50, 43, 43]])
        proof = generator_certificate(plan, score, ['I', 'V'])
        self.assertIn('rootSchedule.all lowestIsRoot) = true', proof['source'])
        self.assertIn('playsRoots certifiedScore.voices[1]) = false', proof['source'])
        tied = build_score([[60, 64, 67, 71], [dict(pitch=48, duration=[4, 1])]])
        proof = generator_certificate(plan, tied, ['I', 'V'])
        self.assertIn('playsRoots certifiedScore.voices[1]) = false', proof['source'])
        result = solve(plan, max_solutions=1)
        version = current(result.select(result.candidates[0]).commit())
        score, harmony = version['score'], version['spec']['generator']['harmony']
        old = _certificate(plan, score, harmony, verify_plan(plan, score, harmony), None, legacy_bass=True)
        self.assertEqual(old['scope']['projected'], ['range', 'actual_bass'])
        self.assertNotIn('root_1_checked', old['expected'])
        source = old['source'].encode()
        self.assertEqual(replay_generator(version, None, archived_source=source), old)
        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
            replay_generator(version, None, archived_source=source + b'\n')

    def test_native_path_and_cycle(self):
        score = build_score([[dict(pitch=k, source=dict(degree=d)) for k, d in [(60, 'Sa'), (62, 'Re'), (60, 'Sa')]]])
        plan = Plan.from_score(score).mode('v0', degrees={'Sa': 0, 'Re': 2, 'alt': 0}, ascending=['Sa', 'Re'],
                                           descending=['Re', 'Sa', 'alt'], cycle=2, landing='Sa')
        proof = generator_certificate(plan, score, ['I'])
        self.assertEqual(proof['scope']['projected'], ['range', 'material_event_identity_and_metadata',
                                                      'native_path_and_cycle'])
        self.assertEqual(proof['program'], 'passed')
        self.assertIn('mode_checked', proof['expected'])
        for i, value in [(1, 'Sa'), (2, 'alt')]:
            changed = deepcopy(score)
            changed['voices'][0][i]['source']['degree'] = value
            negative = generator_certificate(plan, changed, ['I'])
            self.assertEqual(negative['program'], 'failed')
            self.assertIn('= false := by decide', negative['source'].split('theorem mode_checked')[1])
            self.assertFalse(verify_plan(plan, changed, ['I'])['native'][i]['valid'])

    def test_verify_rechecks_frozen_plan(self):
        result = solve(self.plan, max_solutions=1)
        version = current(result.select(result.candidates[0]).commit())
        score, spec = version['score'], version['spec']
        self.assertEqual(verify(score, spec)['status'], 'passed')
        broken = deepcopy(score)
        broken['voices'][0][1]['pitch'] = c._pitch_from_midi(keys(result.candidates[0])[1] + 1)
        report = verify(broken, spec)
        self.assertEqual(report['status'], 'failed')
        self.assertIn('return', {v['kind'] for v in report['violations']})
        self.assertEqual(report['rule_evidence']['generator'], verify_plan(self.plan, broken, self.harmony))
        renamed = deepcopy(score)
        renamed['voices'][0][0]['id'] = 'forged'
        self.assertIn('stale_generator_evidence', {v['kind'] for v in verify(renamed, spec)['violations']})

    def test_dual_certificate_inventory_and_legacy_package(self):
        result = solve(self.plan, max_solutions=1)
        project = result.select(result.candidates[0]).commit()
        files = release.freeze(project)
        sources = acceptance.package_sources(project, files)
        self.assertEqual(set(sources), {'proof', 'generator_proof'})
        for source, expected in sources.values():
            missing = source.replace('theorem ' + expected[0], 'theorem unrelated')
            with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                acceptance.check_declarations(missing, expected)
        source, expected = sources['generator_proof']
        missing = source.replace('theorem bass_checked', 'theorem unrelated')
        frozen = json.loads(files['generator.json'])
        frozen.update(source_sha256=c.digest(missing), expected=[x for x in expected if x != 'bass_checked'] + ['unrelated'])
        files.update({'generator.json': c.canonical(frozen), 'generator.lean': missing.encode()})
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            acceptance.package_sources(project, files)
        old = new_project('Legacy', self.score, empty_spec())
        self.assertEqual(set(acceptance.package_sources(old, release.freeze(old))), {'proof'})
