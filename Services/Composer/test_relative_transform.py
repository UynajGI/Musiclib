from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Relative, Rest, build_score, current, in_scale,
                               resolve_pattern, solve, transform, verify_plan)
from Services.Composer.composer import _midi_pitch
from Services.Composer.generator_proof import replay_generator


class RelativeTransform(unittest.TestCase):
    def test_composition_resolution_and_replay(self):
        line = [Note(Relative('degree', 3), id='start'), Rest(), Note(Relative('previous', 2)),
                Note(Relative('chord', 3))]
        first = transform(line, transpose=3, stretch=Fraction(1, 2))
        moved = transform(first, axis=65, transpose=2)
        settings = dict(key='C major', harmony=['I', 'V'], width=1, low=60)
        resolved = resolve_pattern(moved, **settings)
        expected = [65, None, 63, 67]
        self.assertEqual([_midi_pitch(e.pitch) if isinstance(e, Note) else None for e in resolved], expected)
        self.assertEqual(resolved[0].origin[0]['source'], 'start')
        self.assertEqual(resolved[3].origin[-1]['chord'], 'V')
        self.assertEqual(line[0].pitch, Relative('degree', 3))
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 2)], parts={'x': (63, 68)})
        plan = plan.harmony(['I', 'V']).line('x', moved)
        result = solve(plan, max_solutions=None)
        self.assertEqual({tuple(r.harmony) for r in result.candidates}, {('I', 'V'), ('V', 'V')})
        chosen = next(r for r in result.candidates if r.harmony[0] == 'I')
        pitches = [event['pitch'] for event in chosen.score['voices'][0]]
        self.assertEqual(pitches, [e.pitch if isinstance(e, Note) else None for e in resolved])
        version = current(json.loads(json.dumps(result.select(chosen).commit())))
        self.assertEqual(replay_generator(version, None)['program'], 'passed')
        for index in (0, 2, 3):
            bad = deepcopy(chosen.score)
            bad['voices'][0][index]['pitch'] = dict(letter='E', alter=0, octave=4)
            report = verify_plan(plan, bad, chosen.harmony)
            self.assertIn(dict(kind='material', part='x'), report['violations'])

    def test_transform_evidence(self):
        from Services.Composer import audit_generator, evidence_coverage
        line = transform([Note(Relative('degree', 3)), Rest(), Note(Relative('previous', 2)),
                          Note(Relative('chord', 3))], axis=65, transpose=-1)
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (60, 69)})
        plan = plan.line('x', line)
        candidate = solve(plan).candidates[0]
        with TemporaryDirectory() as directory:
            for index in (None, 0, 2, 3):
                score = deepcopy(candidate.score)
                if index is not None:
                    score['voices'][0][index]['pitch']['alter'] += 1
                args = plan, score, candidate.harmony
                coverage = evidence_coverage(*args)
                rows = {r['rule']['parameters']['index']: r for r in coverage['rules']
                        if r['rule']['kind'] == 'relative_transform'}
                self.assertEqual(set(rows), {0, 2, 3})
                self.assertEqual({i for i,r in rows.items() if not r['truth']},
                                 set() if index is None else {0, 2} if index == 0 else {index})
                if os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit_generator(*args, Path(directory) / f'Relative{index}.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))

    def test_archived_relative_source(self):
        from hashlib import sha256
        from Services.Composer import check_coverage
        from Services.Composer.generator_proof import _certificate
        line = transform([Note(Relative('degree', 3)), Rest(), Note(Relative('previous', 2)),
                          Note(Relative('chord', 3))], axis=65, transpose=-1)
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (60, 69)}).line('x', line)
        result = solve(plan)
        picked = result.candidates[0]
        version = current(result.select(picked).commit())
        old = _certificate(plan, picked.score, picked.harmony, picked.evidence, None, legacy_relative=True)
        source = old['source'].encode()
        self.assertEqual(sha256(source).hexdigest(), '46fc15394f9abe4916c808a17b20037d8ccdf3a0f566405b0f817c7b480db7e8')
        self.assertIn('relative_transform', old['scope']['python_only'])
        self.assertNotIn('relative_scale_and_chord_domains', old['scope']['projected'])
        self.assertEqual(replay_generator(version, None, archived_source=source), old)
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            check_coverage(plan, old['source'])
        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
            replay_generator(version, None, archived_source=source + b'\n')

    def test_joint_support_and_cross_bar_interval(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'x': (63, 65)})
        source = [Note(Relative('chord', 2)), Rest(), Note(Relative('previous', 1), 2)]
        moved = transform(source, axis=63, transpose=3)
        alternative = transform([Note(Relative('degree', 1), 2)], transpose=2)
        plan = plan.harmony(['I', 'V']).rhythm_map('x', [[moved[:2], alternative], [moved[2:]]])
        for propagation in (False, True):
            result = solve(plan, propagate=propagation, max_solutions=None)
            self.assertEqual({tuple(r.harmony) for r in result.candidates}, {('I', 'I'), ('I', 'V')})
            for candidate in result.candidates:
                line = candidate.score['voices'][0]
                self.assertEqual([_midi_pitch(line[i]['pitch']) for i in (0, 2)], [65, 64])
                self.assertEqual(verify_plan(plan, candidate.score, candidate.harmony)['status'], 'passed')

    def test_local_key_spelling_and_retrograde(self):
        line = transform([Note(Relative('chord', 3)), Note(Relative('degree', 5))],
                         reverse=True, transpose=-7)
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 61)})
        plan = plan.progression([(1, 'I'), (1, 'I')], keys={'B': 'Db major'}, functional=False)
        plan = plan.line('x', line).require(in_scale('x'))
        candidate, = solve(plan, max_solutions=None).candidates
        self.assertEqual([e['pitch'] for e in candidate.score['voices'][0]],
                         [dict(letter='C', alter=0, octave=4), dict(letter='D', alter=-1, octave=4)])
        self.assertEqual([e.origin[0]['source'] for e in line], [1, 0])

    def test_impossible_transforms(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 62)})
        root = [Note(Relative('degree', 1))]
        outside = transform(root, transpose=132)
        invalid = [plan.line('x', outside), plan.line('x', transform(root, transpose=1)).require(in_scale('x')),
                   plan.line('x', transform([Note(Relative('chord', 4))], axis=60)),
                   plan.line('x', transform([Note(Relative('previous', -2))], axis=60)),
                   plan.line('x', transform([Note()], transpose=70))]
        for case in invalid:
            for propagation in (False, True):
                with self.subTest(plan=case.data['lines'], propagate=propagation):
                    result = solve(case, max_solutions=None, propagate=propagation)
                    self.assertEqual(result.record['status'], 'infeasible_in_domain')
        report = verify_plan(invalid[0], build_score([[60]]), ['I'])
        self.assertIn(dict(kind='material', part='x'), report['violations'])
        with self.assertRaisesRegex(ValueError, 'MIDI'):
            resolve_pattern(outside, key='C major', harmony=['I'], width=1, low=60)

    def test_legacy_and_invalid_data(self):
        base = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        line = [Note(Relative('degree', 1))]
        plan = base.line('x', line)
        self.assertEqual(plan.data['lines']['x'][0]['relative'], dict(reference='degree', value=1))
        self.assertEqual(Plan.restore(plan.data).raw, plan.raw)
        self.assertTrue(solve(Plan.restore(plan.data)).feasible)
        twice = transform(transform(line, axis=65), axis=65)
        self.assertEqual(twice[0].pitch, line[0].pitch)
        for change in (dict(direction=0, offset=0), dict(direction=True, offset=1),
                       dict(direction=-1, offset=1.5), dict(offset=1)):
            data = plan.data
            data['lines']['x'][0]['relative'].update(change)
            with self.assertRaisesRegex(ValueError, 'relative'):
                Plan.restore(data)
        for kwargs in (dict(transpose=1.5), dict(axis=True)):
            with self.assertRaises(ValueError):
                transform(line, **kwargs)
