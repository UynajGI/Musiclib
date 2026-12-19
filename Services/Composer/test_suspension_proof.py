import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, audit_generator, build_score, evidence_coverage,
                               generator_certificate, section_cadence, solve)
from Services.Composer.generator_harmony import suspension
from Services.Composer.test_suspension import figured, progression


def soprano():
    plan = figured().line('s', [Note(77, 3), Note(76)])
    candidate, = solve(plan).candidates
    return plan, candidate.score, candidate.harmony


def tenor():
    plan = Plan(key='C major', meter=(3, 4), sections=[('A', 1)], parts={p: (40, 79) for p in 'satb'})
    plan = suspension(plan.progression([(2, 'V'), (1, 'I')], chorale='figured'), 't', slot=1)
    for part, left, right in [('s', 71, 72), ('a', 67, 64), ('b', 55, 48)]:
        plan = plan.line(part, [Note(left, 2), Note(right)])
    plan = plan.line('t', [Note(62, (5, 2)), Note(60, (1, 2))])
    candidate, = solve(plan).candidates
    return section_cadence(plan, 'A', 'perfectAuthentic'), candidate.score, candidate.harmony


def changed(*notes):
    plan, score, harmony = soprano()
    line = [dict(pitch=k, duration=[d, 1]) for k, d in notes]
    return plan, build_score([line, *score['voices'][1:]]), harmony


def rules(*args):
    return {row['declaration']: row for row in evidence_coverage(*args)['rules']}


class SuspensionProof(unittest.TestCase):
    def test_suspended_seventh(self):
        args = soprano()
        cert = generator_certificate(*args)
        rows = rules(*args)
        self.assertEqual(cert['program'], 'passed')
        self.assertIn('suspension_1_0', cert['scope']['score'])
        self.assertIn('m.stepDown', cert['source'])
        self.assertTrue(all(r['truth'] for r in rows.values()))
        self.assertEqual(rows['suspension_1_0_checked']['rule']['kind'], 'suspension')
        self.assertEqual(rows['span_1_checked']['instances'][0]['outside'], [77])
        self.assertIn('suspendedSpan', rows['span_1_checked']['expression'])
        self.assertIn('release1.any', rows['resolution_1_0_checked']['expression'])
        self.assertEqual(rows['resolution_1_0_checked']['instances'][0]['events'], args[1]['voices'][0])
        self.assertNotIn('release1', rows['resolution_1_1_checked']['expression'])

    def test_inner_voice_and_strict_ending(self):
        rows = rules(*tenor())
        for name in ('suspension_1_2', 'span_1', 'resolution_1_2'):
            self.assertTrue(rows[name + '_checked']['truth'])
        self.assertFalse(rows['section_cadence_0_checked']['truth'])
        self.assertIn('closingSpan', rows['section_cadence_0_checked']['expression'])

    def test_invalid_suspensions(self):
        for notes in [((78, 3), (76, 1)), ((79, 3), (76, 1)), ((77, 2), (77, 1), (76, 1)),
                      ((77, 4),), ((77, 3), (None, 1)), ((77, 3), (72, 1)), ((77, 3), (75, 1)),
                      ((77, 3), (dict(letter='F', alter=-1, octave=5), 1))]:
            with self.subTest(notes=notes):
                rows = rules(*changed(*notes))
                for name in ('suspension_1_0', 'span_1', 'resolution_1_0'):
                    self.assertFalse(rows[name + '_checked']['truth'])

    def test_other_voices_must_match_chord(self):
        for pitches in ((71, 77, 72), (71, 72, 74)):
            with self.subTest(pitches=pitches):
                plan, score, harmony = soprano()
                voices = score['voices']
                alto = [dict(pitch=pitches[0], duration=[2, 1]), *pitches[1:]]
                rows = rules(plan, build_score([voices[0], alto, *voices[2:]]), harmony)
                self.assertTrue(rows['suspension_1_0_checked']['truth'])
                self.assertFalse(rows['span_1_checked']['truth'])

    def test_bass_inversion_before_and_after_release(self):
        plan, score, harmony = soprano()
        for i in (1, 3):
            with self.subTest(index=i):
                bass = [dict(pitch=55, duration=[2, 1])]
                bass.extend(dict(pitch=52 if j == i else 48, duration=[1, 2]) for j in range(4))
                changed_score = build_score([*score['voices'][:3], bass])
                rows = rules(plan, changed_score, harmony)
                self.assertTrue(rows['suspension_1_0_checked']['truth'])
                self.assertFalse(rows['span_1_checked']['truth'])

    def test_ordinary_source_unchanged(self):
        plan = progression('figured').line('s', [Note(77, 2), Note(76, 2)])
        candidate, = solve(plan).candidates
        from Services.Composer.generator_proof import _certificate, verify_plan

        args = plan, candidate.score, candidate.harmony
        cert = _certificate(*args, verify_plan(*args), None, legacy_material=True)
        self.assertEqual(cert['source_sha256'], '59a7cf1e4200a6b095be27a31182922dbd7f9423e47811b3db3004a5d03955bf')
        current = generator_certificate(*args)
        self.assertEqual(current['source_sha256'], '97971e593806c0750679874aa07985f7b23fa9a00e75d8d2c12977c15ee528f6')
        self.assertEqual(set(current['expected']) - set(cert['expected']),
                         {f'material_{i}_checked' for i in range(4)})

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_suspension_kernel(self):
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        cases = [soprano(), tenor(), changed((77, 2), (77, 1), (76, 1)),
                 changed((77, 3), (dict(letter='F', alter=-1, octave=5), 1))]
        with TemporaryDirectory() as directory:
            for i, args in enumerate(cases):
                with self.subTest(index=i):
                    cert = audit_generator(*args, Path(directory) / f'Suspension{i}.lean', root)
                    coverage = evidence_coverage(*args, audit=cert)
                    row, = [r for r in coverage['rules'] if r['rule']['kind'] == 'suspension']
                    self.assertEqual(row['audit'], 'external_report_checked')
                    self.assertEqual(row['truth'], i < 2)
