from copy import deepcopy
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import Chord, Note, Plan, build_score, solve, verify_plan
from Services.Composer.generator_harmony import analyze, cadence_ok, connects, spelled


SATB = {'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}
DUO = {'top': (60, 76), 'bass': (36, 55)}


def closing(key, pair, cadence):
    plan = Plan(key=key, meter=(2, 4), sections=[('close', 1)], parts=SATB)
    return plan.progression([(1, symbol) for symbol in pair], cadence=cadence, chorale=True)


def borrowed_audit_cases():
    plagal = ['borrowed:IV', 'I']
    plan = closing('C major', plagal, 'plagal')
    score = build_score([[72, 72], [68, 67], [65, 64], [53, 48]])
    score['voices'][1][0]['pitch'] = dict(letter='A', alter=-1, octave=4)
    yield plan, score, plagal
    for voice, key in ((1, 69), (3, 48)):
        changed = deepcopy(score)
        changed['voices'][voice][0]['pitch'] = build_score([[key]])['voices'][0][0]['pitch']
        yield plan, changed, plagal
    authentic = ['borrowed:V7', 'i']
    plan = closing('C minor', authentic, 'perfectAuthentic')
    score = build_score([[74, 72], [71, 72], [65, 63], [55, 60]])
    score['voices'][2][1]['pitch'] = dict(letter='E', alter=-1, octave=4)
    yield plan, score, authentic
    for voice, key in ((1, 67), (2, 67), (0, 67)):
        changed = deepcopy(score)
        changed['voices'][voice][1]['pitch'] = build_score([[key]])['voices'][0][0]['pitch']
        yield plan, changed, authentic
    extended = ['borrowed:V13']
    plan = Plan(key='C major', meter=(1, 4), sections=[('a', 1)], parts=DUO).progression([(1, extended)])
    score = build_score([[68], [43]])
    score['voices'][0][0]['pitch'] = dict(letter='A', alter=-1, octave=4)
    yield plan, score, extended
    yield plan, build_score([[69], [43]]), extended


class Borrowed(unittest.TestCase):
    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_borrowed_kernel(self):
        from Services.Composer import audit_generator
        with TemporaryDirectory() as directory:
            for i, args in enumerate(borrowed_audit_cases()):
                with self.subTest(index=i):
                    audit_generator(*args, Path(directory) / f'Borrowed{i}.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))

    def test_parallel_scale_spelling_and_inversion(self):
        self.assertEqual(Chord('borrowed:IV').tones('C major'), [5, 8, 0])
        a = analyze('Db major', 'borrowed:IV7@3')
        self.assertEqual(a['key'], 'Db major')
        self.assertEqual(a['tones'], [6, 9, 1, 4])
        self.assertEqual(a['bass'], a['seventh'])
        self.assertEqual(spelled(a, 69), dict(letter='B', alter=-2, octave=4))
        self.assertEqual(spelled(a, 64), dict(letter='F', alter=-1, octave=4))
        self.assertEqual(Chord('borrowed:V13').tones('C minor'), [7, 11, 2, 5, 9, 0, 4])
        self.assertEqual(Chord('borrowed:V13').tones('C major'), [7, 10, 2, 5, 8, 0, 3])
        for bad in ('borrowed:V/IV', 'borrowed:IV@3', 'borrowed:V7@4', 'borrowed:VIII', 'borrowed:'):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                analyze('C major', bad)

    def test_function_and_targets(self):
        for mode, regions in [('major', ['T', 'P', 'T', 'P', None, 'T', None]),
                              ('minor', ['T', 'P', 'T', 'P', 'D', 'T', 'D'])]:
            for degree, region in zip('I II III IV V VI VII'.split(), regions, strict=True):
                a = analyze('F# ' + mode, 'borrowed:' + degree)
                self.assertTrue(a['borrowed'])
                self.assertFalse(a['tonic'])
                self.assertEqual(a['region'], region)
                self.assertEqual(a['target'], 6 if region == 'D' else None)
                self.assertEqual(a['dominant'], region == 'D' and degree == 'V')
        self.assertFalse(connects(analyze('C major', 'V7/IV'), analyze('C major', 'borrowed:IV')))
        self.assertTrue(connects(analyze('C major', 'borrowed:IV'), analyze('C major', 'I@2')))
        self.assertFalse(connects(analyze('C major', 'I@2'), analyze('C major', 'borrowed:V')))

    def test_cadence_identity(self):
        for mode, form, left, right, expected in (
                ('minor', 'phrygianHalf', 'iv@1', 'borrowed:V', True),
                ('minor', 'phrygianHalf', 'borrowed:IV@1', 'V', False),
                ('minor', 'half', 'borrowed:IV@1', 'borrowed:V', True),
                ('minor', 'deceptive', 'borrowed:V', 'VI', True),
                ('major', 'deceptive', 'V', 'borrowed:VI', False),
                ('major', 'perfectAuthentic', 'V', 'borrowed:I', False),
                ('minor', 'imperfectAuthentic', 'borrowed:V@1', 'i', True),
                ('major', 'plagal', 'borrowed:IV@1', 'I', False)):
            with self.subTest(form=form, left=left, right=right):
                a, b = analyze('C ' + mode, left), analyze('C ' + mode, right)
                self.assertEqual(cadence_ok(form, a, b, 60 + b['tones'][0]), expected)

    def test_borrowed_sixth_degree_requires_doubled_root(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('a', 1)], parts=SATB)
        plan = plan.progression([(1, 'borrowed:VI')], chorale=True)
        for soprano, expected in ((68, 'passed'), (72, 'failed')):
            score = build_score([[soprano], [63], [60], [44]])
            for v, key in zip(score['voices'], (soprano, 63, 60, 44), strict=True):
                v[0]['pitch'] = spelled(analyze('C major', 'borrowed:VI'), key)
            report = verify_plan(plan, score, ['borrowed:VI'])
            self.assertEqual(report['status'], expected)
            if expected == 'failed':
                self.assertEqual([x['kind'] for x in report['violations']], ['distribution'])

    def test_score_recheck(self):
        failures = [None, 'chord_tone', 'actual_inversion', None, 'resolution', 'resolution', 'cadence',
                    None, 'chord_tone']
        for args, failure in zip(borrowed_audit_cases(), failures, strict=True):
            with self.subTest(harmony=args[2], failure=failure):
                report = verify_plan(*args)
                self.assertEqual(report['status'], 'failed' if failure else 'passed')
                if failure:
                    self.assertIn(failure, {x['kind'] for x in report['violations']})

    def test_chorale_search_and_respelling(self):
        for key, pair, form in [('C major', ['borrowed:IV', 'I'], 'plagal'),
                                ('C minor', ['borrowed:V7', 'i'], 'perfectAuthentic')]:
            plan = closing(key, pair, form)
            candidate = solve(plan, max_solutions=1).candidates[0]
            self.assertEqual(verify_plan(plan, candidate.score, pair)['status'], 'passed')
            if key == 'C major':
                changed = deepcopy(candidate.score)
                pitch = next(v[0]['pitch'] for v in changed['voices'] if v[0]['pitch']['letter'] == 'A')
                self.assertEqual(pitch['alter'], -1)
                pitch.update(letter='G', alter=1)
                self.assertIn('spelling', {x['kind'] for x in verify_plan(plan, changed, pair)['violations']})

    def test_fixed_bass_and_shared_melody_across_local_keys(self):
        plan = Plan(key='C minor', meter=(1, 4), parts=DUO, sections=[('a', 1), ('b', 1)])
        choices = ['IV@1', Chord('borrowed:IV', 1)]
        plan = plan.progression([(1, choices), (1, choices)], keys={'b': 'C major'})
        plan = plan.line('top', [Note(72, 2)]).line('bass', [Note(45), Note([44])])
        restored = Plan.restore(json.loads(json.dumps(plan.data)))
        for order in ('segmented', 'harmony_first', 'melody_first'):
            result = solve(restored, order=order, max_solutions=None)
            self.assertEqual([c.harmony for c in result.candidates], [['borrowed:IV@1'] * 2])
            candidate = result.candidates[0]
            self.assertEqual(candidate.score['voices'][1][1]['pitch'], dict(letter='A', alter=-1, octave=2))
            self.assertEqual(verify_plan(restored, candidate.score, candidate.harmony)['status'], 'passed')

    def test_legacy_labels(self):
        self.assertEqual(analyze('C major', 'iv')['tones'], [5, 9, 0])
        for symbol in ('i', 'V', 'v', 'VII7', 'V13@2', 'V7/V'):
            self.assertNotIn('borrowed', analyze('C minor', symbol))
