from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Relative, Rest, acceptance, audit_generator, build_score,
                               check_coverage, composer as c, evidence_coverage, generator_certificate,
                               in_scale, solve, verify_plan)
from Services.Composer.generator_proof import _certificate, replay_generator


def base():
    return Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (48, 78)})


def revision():
    result = solve(base(), max_solutions=1)
    picked = result.candidates[0]
    return result.select(picked).reopen(part='x', beats=(0, 2), fields=['rhythm']), picked.score


class MaterialEvidence(unittest.TestCase):
    def checked(self, plan, score):
        args = plan, score, ['I', 'I']
        audit = None
        if root := os.environ.get('COMPOSER_LEAN_ROOT'):
            with TemporaryDirectory() as tmp:
                audit = audit_generator(*args, Path(tmp) / 'Material.lean', Path(root))
        result = evidence_coverage(*args, audit=audit)
        self.assertEqual(result['violations'], verify_plan(*args)['violations'])
        if audit:
            for row in result['rules']:
                self.assertIn('axioms', row)
        return result

    def test_bound_pitch_spelling_rest_duration_and_metadata(self):
        score = build_score([[61, None, 64, 67]])
        plan = base().bind('x', score=score)
        good = self.checked(plan, score)
        self.assertEqual(good['compliance'], 'passed')
        self.assertIn('material_event_identity_and_metadata', good['scope']['projected'])
        changes = []
        for field, value in [('pitch', dict(letter='D', alter=-1, octave=4)), ('id', 'stale'), ('velocity', 37)]:
            changed = deepcopy(score)
            changed['voices'][0][0][field] = value
            changes.append(changed)
        changed = deepcopy(score)
        changed['voices'][0][1]['pitch'] = changed['voices'][0][0]['pitch']
        changes.append(changed)
        changed = deepcopy(score)
        changed['voices'][0][0]['duration'] = [3, 2]
        changed['voices'][0][1]['duration'] = [1, 2]
        changes.append(changed)
        for changed in changes:
            with self.subTest(score=changed):
                bad = self.checked(plan, changed)
                self.assertEqual(bad['compliance'], 'failed')
                self.assertFalse(bad['rules'][0]['truth'])

    def test_material_and_rhythm_alternatives(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (48, 78), 'y': (48, 78)})
        plan = plan.line('x', [Note(60), Rest(), Note(Relative('previous', 4)), Note(Relative('degree', 3))])
        plan = plan.rhythm_map('y', [[[Note(60, 2)], [Note([60, 62]), Rest()]],
                                     [[Note(Relative('previous', 4)), Note(Relative('chord', 3))]]])
        good = self.checked(plan, build_score([[60, None, 64, 64], [60, None, 64, 67]]))
        self.assertEqual(good['compliance'], 'passed')
        self.assertEqual([r['instances'][0]['matches'] for r in good['rules']], [[0], [1], [0]])
        self.assertNotIn('rhythm_map', good['scope']['python_only'])
        bad = self.checked(plan, build_score([[60, None, 63, 64], [61, None, 64, 67]]))
        self.assertEqual([r['truth'] for r in bad['rules']], [False, False, False])
        other = build_score([[60, None, 64, 64], [dict(pitch=60, duration=[2, 1]), 64, 67]])
        self.assertEqual(self.checked(plan, other)['rules'][1]['instances'][0]['matches'], [0])

    def test_single_rhythm_violation(self):
        plan = base().rhythm('x', [[Note([60, 62]), Rest()]])
        for key, valid in [(60, True), (61, False)]:
            report = self.checked(plan, build_score([[key, None, 62, None]]))
            self.assertEqual(report['compliance'], 'passed' if valid else 'failed')
            first, second = report['rules']
            self.assertEqual(first['declaration'], 'rhythm_0_0_checked')
            self.assertEqual((first['count'], first['truth'], first['violations']), (1, valid, int(not valid)))
            instance, = first['instances']
            self.assertEqual(instance['matches'], [0] if valid else [])
            self.assertEqual((second['truth'], second['violations']), (True, 0))

    def test_empty_bar_and_pickup(self):
        plan = Plan(key='C major', meter=(2, 4), pickup=1, sections=[('A', 2)], parts={'x': (48, 78)})
        plan = plan.rhythm_map('x', [[[Rest()]], [[2]]])
        good = build_score([[None, dict(pitch=60, duration=[2, 1])]])
        self.assertEqual(self.checked(plan, good)['compliance'], 'passed')
        bad = self.checked(plan, build_score([[dict(pitch=60, duration=[3, 1])]]))
        self.assertEqual([r['truth'] for r in bad['rules']], [False, False])
        self.assertEqual(bad['rules'][1]['instances'][0]['events'], [])

    def test_edit_window_and_locks(self):
        plan, score = revision()
        changed = deepcopy(score)
        line = changed['voices'][0]
        line[0]['pitch'] = None
        self.assertEqual(self.checked(plan, changed)['compliance'], 'passed')
        for field in ('rest', 'pitch'):
            target = plan.lock('x', [field])
            for candidate, valid in [(score, True), (changed, False)]:
                locked = self.checked(target, candidate)
                row, = locked['rules']
                self.assertEqual(row['declaration'], 'edit_lock_0_checked')
                self.assertEqual((row['count'], row['truth'], row['violations']), (2, valid, int(not valid)))
                self.assertEqual([item['fields'] for item in row['instances']], [[] if valid else [field], []])
        line[0]['id'] = 'new'
        self.assertEqual(self.checked(plan, changed)['compliance'], 'passed')
        self.assertEqual(self.checked(plan.lock('x', ['duration']), changed)['rules'][0]['violations'], 2)
        moved = deepcopy(score)
        moved['voices'][0][0]['duration'] = [5, 2]
        moved['voices'][0][1]['duration'] = [3, 2]
        first, second = self.checked(plan, moved)['rules'][0]['instances']
        self.assertEqual(first['fields'], ['duration'])
        self.assertEqual(second['fields'], ['duration', 'onset'])
        absent = evidence_coverage(base().lock('x', ['pitch']), score, ['I', 'I'])
        self.assertEqual(absent['compliance'], 'incomplete')
        self.assertEqual(absent['missing'][0]['reason'], 'missing_parent_score')

    def test_replay_with_controls_and_previous_material_format(self):
        plan = base().line('x', [Note(60), Rest(), Note(64), Note(67)]).require(in_scale('x'))
        result = solve(plan, max_solutions=1)
        picked = result.candidates[0]
        version = c.current(result.select(picked).commit())
        for legacy in (False, True):
            proof = (_certificate(plan, picked.score, picked.harmony, picked.evidence, None, legacy_material=True)
                     if legacy else generator_certificate(plan, picked.score, picked.harmony))
            self.assertEqual('material_0_checked' in proof['expected'], not legacy)
            self.assertIn('control_scale_0_checked', proof['expected'])
            source = proof['source'].encode()
            self.assertEqual(replay_generator(version, None, archived_source=source), proof)
            with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                replay_generator(version, None, archived_source=source + b' ')

    def test_tamper_score_plan_and_locked_window(self):
        plan = base().line('x', [Note(60), Rest(), Note(64), Note(67)])
        score = build_score([[60, None, 64, 67]])
        rhythm = base().rhythm('x', [[Note([60, 62]), Rest()], [Note(64), Note(67)]])
        edit, original = revision()
        changed = deepcopy(original)
        changed['voices'][0][0]['pitch'] = None
        cases = [(plan, score, '⟨.C, 0, 4⟩', '⟨.D, 0, 4⟩'),
                 (plan, score, 'e.pitch.isNone', 'e.pitch.isSome'),
                 (rhythm, score, '[60, 62]', '[61, 62]'),
                 (edit, changed, '[0, 1, 2, 3])]', '[0, 1, 2])]')]
        for plan, score, old, new in cases:
            with self.subTest(change=new):
                proof = generator_certificate(plan, score, ['I', 'I'])
                source = proof['source']
                self.assertIn(old, source)
                with self.assertRaisesRegex(ValueError, 'declaration coverage'):
                    check_coverage(plan, source.replace(proof['expected'][-1], 'unrelated'))
                if root := os.environ.get('COMPOSER_LEAN_ROOT'):
                    with TemporaryDirectory() as tmp:
                        target = Path(tmp) / 'Matter.lean'
                        acceptance.audit(source, target, Path(root), proof['expected'])
                        with self.assertRaisesRegex(ValueError, 'Lean failed'):
                            acceptance.audit(source.replace(old, new, 1), target, Path(root), proof['expected'])
