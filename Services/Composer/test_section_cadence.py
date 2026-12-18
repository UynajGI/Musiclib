from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, audit_generator, build_score, evidence_coverage,
                               generator_certificate, section_cadence, solve, verify_plan)


PARTS = {'top': (60, 76), 'bass': (36, 54)}
QUESTION = 'I/period/question'
ANSWER = 'I/period/answer'


def period():
    plan = Plan.movements(key='C major', meter=(2, 4), parts=PARTS,
                          movements={'I': {'period': {'question': 1, 'answer': 1}}})
    return plan.progression([(1, 'I'), (1, ['V7', 'V']), (1, 'V'), (1, 'I')])


def section_cadence_audit_cases():
    plan = section_cadence(section_cadence(period(), QUESTION, 'half'), 'I/period', 'perfectAuthentic')
    score = build_score([[64, 67, 67, 72], [48, 43, 43, 48]])
    harmony = ['I', 'V', 'V', 'I']
    yield plan, score, harmony
    yield plan, score, ['I', 'V7', 'V', 'I']
    for voice, index, key in ((0, 3, 67), (0, 1, None), (1, 1, 47)):
        changed = deepcopy(score)
        changed['voices'][voice][index]['pitch'] = build_score([[key]])['voices'][0][0]['pitch']
        yield plan, changed, harmony


class SectionCadence(unittest.TestCase):
    def test_question_and_answer_search(self):
        source = period().line('top', [Note(64), Note(67), Note(67), Note([67, 72])])
        source = source.line('bass', [Note(k) for k in (48, 43, 43, 48)])
        plan = section_cadence(section_cadence(source, QUESTION, 'half'), ANSWER, 'perfectAuthentic')
        self.assertNotIn('section_cadences', source.data)
        self.assertIsNone(plan.data['cadence'])
        restored = Plan.restore(json.loads(json.dumps(plan.data)))
        self.assertEqual(restored.raw, plan.raw)
        for order in ('segmented', 'harmony_first', 'melody_first'):
            with self.subTest(order=order):
                result = solve(restored, order=order, max_solutions=None)
                self.assertEqual(len(result.candidates), 1)
                candidate = result.candidates[0]
                self.assertEqual(candidate.harmony, ['I', 'V', 'V', 'I'])
                checks = {c['section']: c for c in candidate.evidence['section_cadences']}
                self.assertEqual(checks[QUESTION]['slots'], [0, 1])
                self.assertEqual(checks[ANSWER]['pitch'], 72)
                self.assertTrue(all(c['valid'] for c in checks.values()))
        reasons = {row['rule'] for row in solve(restored, max_solutions=None).record['deletions']}
        self.assertTrue({'section_cadence:' + QUESTION, 'section_cadence:' + ANSWER} <= reasons)

    def test_score_recheck(self):
        expected = [[], [QUESTION], ['I/period'], [QUESTION], [QUESTION]]
        for args, failures in zip(section_cadence_audit_cases(), expected, strict=True):
            with self.subTest(failures=failures):
                report = verify_plan(*args)
                self.assertEqual(report['status'], 'failed' if failures else 'passed')
                self.assertEqual([c['section'] for c in report['section_cadences'] if not c['valid']], failures)
                self.assertEqual([c['section'] for c in report['violations'] if c['kind'] == 'section_cadence'], failures)

    def test_section_declarations(self):
        for args in section_cadence_audit_cases():
            coverage = evidence_coverage(*args)
            rows = [r for r in coverage['rules'] if r['rule'].get('kind') == 'section_cadence']
            self.assertEqual(len(rows), 2)
            self.assertNotIn('section_cadences', coverage['scope']['python_only'])
            for i, row in enumerate(rows):
                self.assertEqual(row['declaration'], f'section_cadence_{i}_checked')
                self.assertEqual(row['truth'], row['instances'][0]['valid'])
                self.assertEqual(row['expression'].count('closingSpan '), 2)
                self.assertIn('cadenceOK', row['expression'])
                self.assertIn(row['expression'], generator_certificate(*args)['source'])

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_section_kernel(self):
        from Services.Composer.test_generator_integration import satb
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        plan = section_cadence(satb(), 'close', 'perfectAuthentic')
        candidate = solve(plan, max_solutions=1).candidates[0]
        cases = [*section_cadence_audit_cases(), (plan, candidate.score, candidate.harmony)]
        with TemporaryDirectory() as directory:
            for i, args in enumerate(cases):
                with self.subTest(index=i):
                    cert = audit_generator(*args, Path(directory) / f'Ending{i}.lean', root)
                    self.assertIn('ComposerProof.section_cadence_0_checked', cert['axioms'])

    def test_pickup_meter_change_modulation_and_held_note(self):
        plan = Plan(key='C major', meter=(2, 4), parts=PARTS, sections=[('q', 1), ('a', 1)],
                    pickup=1, meter_changes={1: (3, 4)})
        half = Fraction(1, 2)
        plan = plan.progression([(half, 'I'), (half, 'V'), (2, 'V'), (1, 'I')],
                                keys={'a': 'G major'}, cadence='perfectAuthentic')
        plan = plan.line('top', [Note(67), Note(69, 2), Note(67)])
        plan = plan.line('bass', [Note(48, half), Note(43, half), Note(50, 2), Note(43)])
        plain = solve(plan).candidates[0]
        self.assertNotIn('section_cadences', plain.evidence)
        plan = section_cadence(section_cadence(plan, 'q', 'half'), 'a', 'perfectAuthentic')
        candidate = solve(plan).candidates[0]
        checks = {c['section']: c for c in candidate.evidence['section_cadences']}
        self.assertEqual(checks['q']['arrival'], [1, 2])
        self.assertEqual(checks['q']['event'], candidate.score['voices'][0][0]['id'])
        self.assertEqual(checks['a']['arrival'], [3, 1])
        self.assertEqual(checks['a']['pitch'], 67)
        self.assertEqual(candidate.score, plain.score)

    def test_other_forms(self):
        for kind, key, chords, soprano, bass in (
                ('imperfectAuthentic', 'C major', ('V', 'I'), (67, 67), (43, 48)),
                ('plagal', 'C major', ('IV', 'I'), (69, 67), (53, 48)),
                ('deceptive', 'C major', ('V', 'VI'), (67, 69), (43, 45)),
                ('phrygianHalf', 'A minor', ('iv@1', 'V'), (69, 68), (41, 40))):
            with self.subTest(kind=kind):
                plan = Plan(key=key, meter=(2, 4), sections=[('A', 1)], parts=PARTS)
                plan = plan.progression([(1, chord) for chord in chords])
                plan = plan.line('top', [Note(k) for k in soprano]).line('bass', [Note(k) for k in bass])
                self.assertTrue(solve(section_cadence(plan, 'A', kind)).feasible)

    def test_rest_and_wrong_form_are_pruned(self):
        for second in (Rest(1), Note(67)):
            source = period().line('top', [Note(64), second, Note(67), Note(72)])
            source = source.line('bass', [Note(k) for k in (48, 43, 43, 48)])
            form = 'half' if isinstance(second, Rest) else 'perfectAuthentic'
            self.assertTrue(solve(source).feasible)
            result = solve(section_cadence(source, QUESTION, form))
            self.assertFalse(result.feasible)
            self.assertFalse(result.record['complete'])
            self.assertIn('section_cadence:' + QUESTION, {row['rule'] for row in result.record['deletions']})

    def test_invalid_requests_and_conflicts(self):
        plan = period()
        for section, kind in (('missing', 'half'), (None, 'half'), (QUESTION, 'unknown')):
            with self.assertRaises(ValueError):
                section_cadence(plan, section, kind)
        for requests in ({}, [], {QUESTION: None}, {QUESTION: 'unknown'}, {'missing': 'half'}):
            with self.assertRaises(ValueError):
                Plan.restore(dict(plan.data, section_cadences=requests))
        plan = section_cadence(plan, ANSWER, 'perfectAuthentic')
        for alias in (ANSWER, 'I/period', 'I'):
            with self.assertRaisesRegex(ValueError, 'conflicting'):
                section_cadence(plan, alias, 'half')
        with self.assertRaisesRegex(ValueError, 'conflicting'):
            Plan.restore(dict(plan.data, cadence='half'))
        with self.assertRaisesRegex(ValueError, 'closing spans'):
            plan.progression([(2, 'I'), (2, 'V')])

    def test_boundary_requires_two_internal_spans(self):
        base = Plan(key='C major', meter=(2, 4), sections=[('q', 1), ('a', 1)], parts=PARTS)
        with self.assertRaisesRegex(ValueError, 'progression'):
            section_cadence(base, 'q', 'half')
        split = base.progression([(1, 'I'), (2, 'V'), (1, 'I')])
        for name in ('q', 'a'):
            with self.assertRaisesRegex(ValueError, 'closing spans'):
                section_cadence(split, name, 'half')
