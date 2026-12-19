from hashlib import sha256
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, acceptance, audit_generator, bass_on_root, build_score,
                               check_coverage, chord_tone_on_downbeat, composer as c, evidence_coverage,
                               final_degree, generator_certificate, in_scale, melodic_motion, solve, verify_plan)
from Services.Composer.generator_proof import _certificate, replay_generator


def controls(parts):
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts=parts)
    return (plan.require(in_scale('x')).require(final_degree('x', 3)).require(chord_tone_on_downbeat('x'))
            .prefer(melodic_motion('x'), (2, 3)))


class ControlEvidence(unittest.TestCase):
    def checked(self, plan, score, harmony):
        args = plan, score, harmony
        audit = None
        if root := os.environ.get('COMPOSER_LEAN_ROOT'):
            with TemporaryDirectory() as tmp:
                audit = audit_generator(*args, Path(tmp) / 'Control.lean', Path(root))
        result = evidence_coverage(*args, audit=audit)
        if audit:
            for row in result['rules']:
                self.assertEqual(row['audit'], 'external_report_checked')
                self.assertIn('axioms', row)
        return result

    def test_independent_failures_and_repeated_rules(self):
        plan = controls({'x': (48, 78), 'y': (48, 78)})
        plan = plan.require(final_degree('x', 1)).require(in_scale('y')).require(chord_tone_on_downbeat('y'))
        plan = plan.prefer(melodic_motion('x'), 0).prefer(melodic_motion('y'), (1, 5))
        score = build_score([[60, None, 64, None], [61, 60, 60, None]])
        report = self.checked(plan, score, ['I'])
        rows = report['rules']
        self.assertEqual(report['compliance'], 'failed')
        self.assertEqual([r['truth'] for r in rows[:6]], [True, True, True, False, False, False])
        self.assertEqual([r['violations'] for r in rows[:6]], [0, 0, 0, 1, 1, 1])
        self.assertEqual([r['count'] for r in rows], [2, 1, 1, 1, 3, 1, 1, 1, 2])
        self.assertEqual(len({r['declaration'] for r in rows}), len(rows))
        self.assertEqual([r['raw_cost'] for r in rows[6:]], [4, 4, 1])
        self.assertEqual([r['cost'] for r in rows[6:]], [[8, 3], [0, 1], [1, 5]])
        self.assertEqual([i['raw_cost'] for i in rows[-1]['instances']], [1, 0])
        for row in rows:
            self.assertIn(row['rule']['id'], report['scope']['score'])
            self.assertIn(row['declaration'], report['declarations'])

    def test_minimal_motion_cost(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (48, 78)})
        for key, weight, cost in [(60, (2, 3), [0, 1]), (61, (2, 3), [2, 3]), (61, (1, 2), [1, 2])]:
            with self.subTest(key=key, weight=weight):
                target = plan.prefer(melodic_motion('x'), weight)
                report = self.checked(target, build_score([[60, key]]), ['I'])
                self.assertEqual(report['compliance'], 'passed')
                row, = report['rules']
                instance, = row['instances']
                self.assertEqual(row['declaration'], 'control_motion_0_checked')
                self.assertEqual((row['count'], row['truth'], row['violations']), (1, True, 0))
                self.assertEqual(instance['raw_cost'], key - 60)
                self.assertEqual(row['cost'], cost)

    def test_local_key_at_onset_and_last_sounding_note(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)], parts={'x': (48, 78)})
        plan = plan.progression([(2, 'I'), (2, 'I')], keys={'B': 'D major'}, functional=False)
        plan = plan.require(in_scale('x')).require(final_degree('x', 3))
        for key, expected in ((66, True), (65, False)):
            score = build_score([[60, 65, key, None]])
            rows = self.checked(plan, score, ['I', 'I'])['rules']
            scale, final = [r for r in rows if r['rule']['id'].startswith('control_')]
            self.assertEqual([x['valid'] for x in scale['instances']], [True, True, expected])
            self.assertEqual(final['truth'], expected)
            self.assertEqual(final['instances'][0]['local_key'], 'D major')
            self.assertEqual(final['instances'][0]['start'], [2, 1])

    def test_pickup_held_note_and_rest_on_score_grid(self):
        plan = Plan(key='C major', meter=(2, 4), pickup=(1, 2), sections=[('A', 3)], parts={'x': (48, 78)})
        plan = plan.harmony(['I', 'V']).require(chord_tone_on_downbeat('x'))
        score = build_score([[dict(pitch=62, duration=[1, 1]), dict(pitch=60, duration=[3, 2]),
                              dict(pitch=None, duration=[2, 1])]])
        row, = self.checked(plan, score, ['I', 'V', 'I'])['rules']
        self.assertEqual([r['start'] for r in row['instances']], [[1, 2], [5, 2]])
        self.assertEqual([r['valid'] for r in row['instances']], [True, False])
        self.assertEqual(row['violations'], 1)

    def test_empty_scale_motion_and_required_final(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (48, 78)})
        plan = plan.require(in_scale('x')).prefer(melodic_motion('x'), 1)
        score = build_score([[None, None]])
        empty = self.checked(plan, score, ['I'])
        self.assertEqual(empty['compliance'], 'incomplete')
        self.assertEqual(len(empty['missing']), 2)
        for row in empty['rules']:
            self.assertEqual((row['count'], row['truth'], row['cost']), (0, None, None))
        final = self.checked(plan.require(final_degree('x', 1)), score, ['I'])
        self.assertEqual(final['compliance'], 'failed')
        self.assertEqual(final['rules'][1]['violations'], 1)
        self.assertFalse(final['rules'][1]['truth'])
        single = evidence_coverage(plan, build_score([[60, None]]), ['I'])
        self.assertEqual(single['compliance'], 'incomplete')
        self.assertIsNone(single['rules'][1]['cost'])

    def test_score_and_parameter_tampering(self):
        plan = controls({'x': (48, 78)})
        score = build_score([[60, None, 64, None]])
        args = plan, score, ['I']
        cert = generator_certificate(*args)
        self.assertEqual(cert['program'], 'passed')
        source = cert['source']
        for name in cert['expected'][2:]:
            with self.assertRaisesRegex(ValueError, 'declaration coverage'):
                check_coverage(plan, source.replace(f'theorem {name}', 'theorem unrelated'))
        if not (root := os.environ.get('COMPOSER_LEAN_ROOT')):
            return
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / 'Control.lean'
            audit = audit_generator(*args, target, Path(root))
            self.assertEqual(evidence_coverage(*args, audit=audit)['compliance'], 'passed')
            other = build_score([[61, None, 64, None]])
            with self.assertRaisesRegex(ValueError, 'audit'):
                evidence_coverage(plan, other, ['I'], audit=audit)
            for old, new in [(c.lean_score_literal(score), c.lean_score_literal(other)),
                             ('[0, 2, 4, 5, 7, 9, 11]', '[1, 2, 4, 5, 7, 9, 11]'),
                             ('(some 3)', '(some 2)'), ('[0, 4, 7]', '[2, 4, 7]'),
                             ('control_motion_0.sum * 2', 'control_motion_0.sum * 3')]:
                with self.subTest(change=new):
                    self.assertIn(old, source)
                    with self.assertRaisesRegex(ValueError, 'Lean failed'):
                        acceptance.audit(source.replace(old, new, 1), target, Path(root), cert['expected'])

    def test_replay_baseline_202b8c9(self):
        plan = controls({'x': (48, 78), 'b': (48, 48)}).require(bass_on_root('b'))
        plan = plan.line('x', [Note(60), Rest(1), Note(64), Rest(1)]).line('b', [Note(48, 4)])
        result = solve(plan, max_solutions=1)
        version = c.current(result.select(result.candidates[0]).commit())
        score = version['score']
        harmony = version['spec']['generator']['harmony']
        historical = _certificate(plan, score, harmony, verify_plan(plan, score, harmony), None, legacy_controls=True)
        source = historical['source'].encode()
        self.assertEqual(sha256(source).hexdigest(), '01981dea01e8d1f723199851327dd9f4ea4255bab5187db41220fe782521ef33')
        proof = replay_generator(version, None, archived_source=source)
        metadata = c.canonical({k: v for k, v in proof.items() if k != 'source'})
        self.assertEqual(sha256(metadata).hexdigest(), '07243c77edce8f3330608ff89e287117929310be294f938a9171481e081e464f')
        current = replay_generator(version, None)
        self.assertIn('control_scale_0_checked', current['expected'])
        self.assertEqual(replay_generator(version, None, archived_source=current['source'].encode()), current)
        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
            replay_generator(version, None, archived_source=source + b' ')
