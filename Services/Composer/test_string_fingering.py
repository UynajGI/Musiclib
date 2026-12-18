from copy import deepcopy
from itertools import product
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, acceptance, audit_generator, build_score, check_coverage,
                               composer, evidence_coverage, generator_certificate, solve, string_fingering,
                               verify_plan)
from Services.Composer.generator_check import midi


VIOLIN = dict(player='P', tuning=(55, 62, 69, 76), positions=(2, 6), finger_offsets=(0, 1),
              shift_ms=1500, max_stopped=2)
GUITAR = dict(player='P', tuning=(40, 45, 50, 55, 59, 64), positions=(1, 4), finger_offsets=(0, 1),
              shift_ms=500, max_stopped=2)


def plan_for(instrument, names):
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={p: (40, 90) for p in names})
    return plan.tempo(120).ensemble({p: dict(instrument=instrument, player='P') for p in names})


def brute_force(keys, shift_ms):
    choices = [(s, 0, 0) for s in (1, 2)] + list(product((1, 2), repeat=3))
    by_key = {k: [(s, p, f) for s, p, f in choices if 58 + 2*s + p + max(0, f-1) == k] for k in keys}
    for a, b, c in product(*(by_key[k] for k in keys)):
        if a[0] == b[0] or (a[2] and b[2] and (a[1] != b[1] or a[2] == b[2])):
            continue
        if c[2] and shift_ms > 500 and any(x[2] and x[1] != c[1] for x in (a, b)):
            continue
        yield a, b, c


class StringFingering(unittest.TestCase):
    def test_solved_violin_clock_and_replay(self):
        plan = plan_for('violin', 'x').tempo(60).perform(seed=3, tempi=[(2, 120)])
        plan = plan.line('x', [Note(57), Rest(2), Note(61)])
        candidate, = solve(plan, max_solutions=1).candidates
        score = candidate.score
        original = deepcopy(score)
        result = string_fingering(plan, score, **VIOLIN)
        self.assertEqual(result['status'], 'feasible')
        self.assertEqual(list(result['assignment'].values()), [dict(string=1, position=p, finger=1) for p in (2, 6)])
        shift, = result['shifts']
        self.assertEqual((shift['available_ms'], shift['required_ms']), ([1500, 1], 1500))
        checked = string_fingering(plan, score, assignment=result['assignment'], **VIOLIN)
        self.assertEqual(checked, result)
        short = string_fingering(plan, score, **dict(VIOLIN, shift_ms=1501))
        self.assertEqual(short['conflict']['kind'], 'shift_time')
        self.assertEqual(score, original)
        changed = deepcopy(score)
        changed['voices'][0][0]['pitch']['alter'] += 1
        self.assertEqual(string_fingering(plan, changed, **VIOLIN)['status'], 'feasible')
        stale = string_fingering(plan, changed, assignment=result['assignment'], **VIOLIN)
        self.assertEqual(stale['status'], 'infeasible_in_domain')
        detuned = dict(VIOLIN, tuning=(56, 62, 69, 76))
        self.assertEqual(string_fingering(plan, score, **detuned)['conflict']['kind'], 'unplayable_pitch')

    def test_plan_search_and_candidate_evidence(self):
        plan = plan_for('violin', 'x').tempo(60).perform(seed=3, tempi=[(2, 120)])
        plan = plan.line('x', [Note((57, 59, 61)), Rest(2), Note((57, 61))]).fingering(**VIOLIN)
        plan = Plan.restore(plan.data)
        result = solve(plan, max_solutions=None)
        self.assertEqual(len(result.candidates), 4)
        self.assertTrue(any(d['rule'] == 'fingering:P' and 59 in d['removed'] for d in result.record['deletions']))
        for candidate in result.candidates:
            report = candidate.evidence['fingerings']['P']
            self.assertEqual(report['status'], 'feasible')
            self.assertEqual(report, string_fingering(plan, candidate.score, **VIOLIN,
                                                      assignment=report['assignment']))
            self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony), candidate.evidence)
            coverage = evidence_coverage(plan, candidate.score, candidate.harmony)
            self.assertEqual(coverage['compliance'], 'passed')
            self.assertIn('string_fingering_search', coverage['scope']['python_only'])
            self.assertIn('performance_clock', coverage['scope']['projected'])
            self.assertIn('fingering_0', coverage['scope']['score'])
            row, = [r for r in coverage['rules'] if r['rule']['id'] == 'fingering:P']
            self.assertEqual(row['instances'], [report])
            self.assertEqual((row['truth'], row['declaration'], row['audit']),
                             (True, 'fingering_0_checked', 'pending'))
            cert = generator_certificate(plan, candidate.score, candidate.harmony)
            self.assertIn(row['expression'], cert['source'])
            with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                check_coverage(plan, cert['source'].replace('theorem fingering_0_checked', 'example'))
        self.assertEqual({midi(c.score['voices'][0][0]) for c in result.candidates}, {57, 61})
        parent = next(c for c in result.candidates if midi(c.score['voices'][0][0]) == 57)
        edit = result.select(parent).reopen(part='x', beats=(3, 4), fields=['pitch'])
        edit = edit.fingering(**dict(VIOLIN, shift_ms=1501))
        revised = solve(edit, max_solutions=None)
        candidate, = revised.candidates
        self.assertEqual(midi(candidate.score['voices'][0][-1]), 57)
        self.assertEqual(verify_plan(edit, candidate.score, candidate.harmony), candidate.evidence)
        self.assertTrue(any(v['kind'] == 'fingering' and v['conflict']['kind'] == 'shift_time'
                            for row in revised.record['complete'] for v in row['violations']))

    def test_certificate_requires_a_witness_per_player(self):
        plan = plan_for('violin', 'x').tempo(60).perform(seed=3, tempi=[(2, 120)])
        plan = plan.line('x', [Note(57), Rest(2), Note(61)])
        candidate, = solve(plan, max_solutions=1).candidates
        plain = generator_certificate(plan, candidate.score, candidate.harmony)
        self.assertNotIn('fingering', plain['source'])
        self.assertNotIn('Syntax.Instruments.Strings', plain['source'])
        for changes, reason, truth in ((dict(shift_ms=1501), 'infeasible_in_domain', False),
                                       (dict(max_nodes=1), 'budget_exhausted', None)):
            constrained = plan.fingering(**dict(VIOLIN, **changes))
            args = constrained, candidate.score, candidate.harmony
            cert = generator_certificate(*args)
            self.assertEqual(cert['source'], plain['source'])
            coverage = evidence_coverage(*args)
            row, = [r for r in coverage['rules'] if r['rule']['id'] == 'fingering:P']
            self.assertEqual((row['truth'], row['audit'], row['declaration']), (truth, 'missing', None))
            self.assertIn(dict(rule='fingering:P', reason=reason), coverage['missing'])
            self.assertEqual(coverage['compliance'], 'failed')
            self.assertEqual(check_coverage(constrained, cert['source'], fingerings=verify_plan(*args)['fingerings']),
                             cert['expected'])

    def test_mixed_player_witnesses(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (55, 90), 'b': (55, 90)})
        plan = plan.tempo(120).ensemble({p: dict(instrument='violin', player=p) for p in 'ab'})
        plan = plan.line('a', [Note(57), Rest(2), Note(61)]).line('b', [Note(55, 4)])
        candidate, = solve(plan, max_solutions=1).candidates
        for player in 'ab':
            plan = plan.fingering(**dict(VIOLIN, player=player))
        coverage = evidence_coverage(plan, candidate.score, candidate.harmony)
        rows = {r['rule']['id']: r for r in coverage['rules']}
        self.assertIsNone(rows['fingering:a']['declaration'])
        self.assertEqual(rows['fingering:b']['declaration'], 'fingering_1_checked')
        self.assertIn('[certifiedScore.voices[1]] [⟨1, 0, 0, 0⟩]', rows['fingering:b']['expression'])
        self.assertNotIn('fingering_0_checked', coverage['declarations'])

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_fingering_kernel_audit(self):
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        plan = plan_for('violin', 'x').tempo(60).perform(seed=3, tempi=[(2, 120)])
        plan = plan.line('x', [Note(57), Rest(2), Note(61)]).fingering(**VIOLIN)
        candidate, = solve(plan, max_solutions=1).candidates
        args = plan, candidate.score, candidate.harmony
        with TemporaryDirectory() as directory:
            target = Path(directory)
            cert = audit_generator(*args, target / 'Violin.lean', root)
            coverage = evidence_coverage(*args, audit=cert)
            row, = [r for r in coverage['rules'] if r['rule']['id'] == 'fingering:P']
            self.assertEqual(row['audit'], 'external_report_checked')
            self.assertEqual(row['axioms'], cert['axioms']['ComposerProof.fingering_0_checked'])
            changed = deepcopy(candidate.score)
            changed['voices'][0][0]['pitch']['alter'] += 1
            mutations = {
                'Pitch': (composer.lean_score_literal(candidate.score), composer.lean_score_literal(changed)),
                'Shift': ('NNRat.divNat 1500 1', 'NNRat.divNat 1501 1'),
                'String': ('⟨1, 2, 1, 2⟩', '⟨0, 2, 1, 2⟩'),
                'Fret': ('⟨1, 2, 1, 2⟩', '⟨1, 2, 1, 3⟩'),
                'Position': ('[2, 6], [0, 1]', '[2, 7], [0, 1]'),
                'Incomplete': (', ⟨1, 6, 1, 6⟩]', ']'),
            }
            for label, (before, after) in mutations.items():
                with self.subTest(label=label):
                    self.assertIn(before, cert['source'])
                    source = cert['source'].replace(before, after, 1)
                    with self.assertRaisesRegex(ValueError, 'Lean failed'):
                        acceptance.audit(source, target / f'{label}.lean', root, cert['expected'])
                    log = (target / f'{label}.log').read_text(encoding='utf-8')
                    self.assertIn('decide', log)
                    self.assertIn('false', log)
            guitar = plan_for('guitar', 'ab').line('a', [Note(41), Note(50), Note(44, 2)])
            guitar = guitar.line('b', [Note(47), Rest(3)]).fingering(**GUITAR)
            duet, = solve(guitar, max_solutions=1).candidates
            audit = audit_generator(guitar, duet.score, duet.harmony, target / 'Guitar.lean', root)
            self.assertIn('⟨3, 0, 0, 0⟩', audit['source'])
            before = '⟨40, 83⟩, 6, 2,'
            self.assertIn(before, audit['source'])
            source = audit['source'].replace(before, '⟨40, 83⟩, 6, 1,', 1)
            with self.assertRaisesRegex(ValueError, 'Lean failed'):
                acceptance.audit(source, target / 'Stopped.lean', root, audit['expected'])

    def test_shared_player_and_budget(self):
        plan = plan_for('guitar', 'ab').line('a', [Note(41, 4)]).line('b', [Note((42, 47), 4)])
        for propagate in (True, False):
            result = solve(plan.fingering(**GUITAR), max_solutions=None, propagate=propagate)
            candidate, = result.candidates
            self.assertEqual(midi(candidate.score['voices'][1][0]), 47)
        short = solve(plan.fingering(**GUITAR, max_nodes=1), max_solutions=None)
        self.assertFalse(short.feasible)
        self.assertEqual(short.record['status'], 'budget_exhausted')
        self.assertEqual(short.record['stop'], 'fingering_budget')
        with self.assertRaises(ValueError):
            plan_for('flute', 'a').fingering(**GUITAR)
        invalid = plan.fingering(**GUITAR).data
        invalid['fingerings']['P']['shift_ms'] = -1
        with self.assertRaises(ValueError):
            Plan.restore(invalid)

    def test_simultaneous_limits_and_open_strings(self):
        plan = plan_for('guitar', 'ab')
        for key, reason in [(42, 'string_busy'), (46, 'finger_busy'), (49, 'position_conflict')]:
            score = build_score([[41, None, None, None], [key, None, None, None]])
            result = string_fingering(plan, score, **GUITAR)
            self.assertEqual(result['conflict']['kind'], reason)
        score = build_score([[41, None, None, None], [47, None, None, None]])
        self.assertEqual(string_fingering(plan, score, **GUITAR)['status'], 'feasible')
        limit = dict(GUITAR, max_stopped=1)
        self.assertEqual(string_fingering(plan, score, **limit)['conflict']['kind'], 'max_stopped')
        score = build_score([[41, 45, 44, None], [50, 50, 50, 50]])
        result = string_fingering(plan, score, **limit)
        self.assertEqual(result['shifts'][0]['available_ms'], [500, 1])
        self.assertEqual(result['assignment']['input-v0-e1'], dict(string=2, position=0, finger=0))
        self.assertEqual(string_fingering(plan_for('violin', 'ab'),
                         build_score([[55]*4, [62]*4]), **VIOLIN)['conflict']['kind'], 'polyphony')

    def test_longest_held_note_prevents_shift(self):
        plan = plan_for('guitar', 'ab')
        score = build_score([[dict(pitch=41, duration=[2, 1]), None, None], [47, None, 49, None]])
        result = string_fingering(plan, score, **GUITAR)
        self.assertEqual(result['conflict']['available_ms'], [0, 1])
        self.assertEqual(string_fingering(plan, score, **dict(GUITAR, shift_ms=0))['status'], 'feasible')
        score = build_score([[dict(pitch=41, duration=[3, 1]), None], [47, None, 49, None]])
        self.assertEqual(string_fingering(plan, score, **dict(GUITAR, shift_ms=0))['conflict']['kind'],
                         'position_conflict')

    def test_backtracking_and_budget(self):
        plan = plan_for('guitar', 'ab')
        score = build_score([[62, None, None, None], [60, None, None, None]])
        cfg = dict(GUITAR, tuning=(60, 62), positions=(1, 2))
        result = string_fingering(plan, score, **cfg)
        self.assertEqual(result['assignment']['input-v0-e0']['string'], 2)
        self.assertGreater(result['nodes'], 2)
        short = string_fingering(plan, score, max_nodes=result['nodes']-1, **cfg)
        self.assertEqual(short['status'], 'budget_exhausted')
        self.assertIsNone(short['assignment'])
        wrong = deepcopy(result['assignment'])
        wrong['input-v0-e0'] = dict(string=1, position=1, finger=2)
        self.assertEqual(string_fingering(plan, score, assignment=wrong, **cfg)['conflict']['kind'], 'string_busy')

    def test_user_defined_finger_count(self):
        plan = plan_for('cello', 'x')
        score = build_score([[54, None, None, None]])
        cfg = dict(VIOLIN, tuning=(36, 43, 50, 57), positions=(7,), finger_offsets=(0, 1, 2, 3, 4))
        result = string_fingering(plan, score, **cfg)
        self.assertEqual(result['assignment']['input-v0-e0'], dict(string=2, position=7, finger=5))
        restricted = dict(cfg, finger_offsets=(0, 1, 2, 3))
        self.assertEqual(string_fingering(plan, score, **restricted)['status'], 'infeasible_in_domain')

    def test_invalid_inputs(self):
        plan = plan_for('violin', 'x')
        score = build_score([[55]*4])
        for changes in (dict(tuning=[]), dict(positions=[0]), dict(positions=[1, 1]), dict(finger_offsets=[1]),
                        dict(max_stopped=3), dict(max_nodes=True), dict(shift_ms=-1), dict(tuning=[False]),
                        dict(assignment={}), dict(player='other')):
            with self.assertRaises(ValueError):
                string_fingering(plan, score, **dict(VIOLIN, **changes))
        for invalid in (build_score([[55]]), build_score([[55]*4, [55]*4])):
            with self.assertRaises(ValueError):
                string_fingering(plan, invalid, **VIOLIN)
        silent = string_fingering(plan, build_score([[None]*4]), **VIOLIN)
        self.assertEqual(silent['conflict']['kind'], 'player_inactive')

    def test_exhaustive_two_strings(self):
        plan = plan_for('guitar', 'ab')
        for shift_ms in (500, 501):
            cfg = dict(GUITAR, tuning=(60, 62), positions=(1, 2), shift_ms=shift_ms)
            for keys in product(range(60, 66), repeat=3):
                a, b, c = keys
                score = build_score([[a, None, c, None], [b, None, None, None]])
                expected = set(brute_force(keys, shift_ms))
                result = string_fingering(plan, score, **cfg)
                self.assertEqual(result['status'], 'feasible' if expected else 'infeasible_in_domain', (keys, shift_ms))
                if expected:
                    rows = result['assignment']
                    actual = tuple((rows[e]['string'], rows[e]['position'], rows[e]['finger'])
                                   for e in ('input-v0-e0', 'input-v1-e0', 'input-v0-e2'))
                    self.assertIn(actual, expected, (keys, shift_ms))
