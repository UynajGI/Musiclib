from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
import json
import unittest
from xml.etree import ElementTree as ET

from Services.Composer import Grammar, Note, Plan, Relative, Rest, current, solve, verify_plan
from Services.Composer.composer import decode_score
from Services.Composer.release import freeze
from Services.IO.musicxml import read_with_part_meters
from Services.Composer.generator_check import midi
from Services.Composer.generator_proof import replay_generator


class Polymeter(unittest.TestCase):
    def setUp(self):
        self.base = Plan(key='C major', meter=(4, 4), sections=[('A', 2), ('B', 1)],
                         parts={'lead': (60, 62), 'bass': (48, 48), 'pad': (55, 55)})

    def test_local_downbeat_domains_and_proof(self):
        import os
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from Services.Composer import audit_generator, chord_tone_on_downbeat, evidence_coverage, harmony_at
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 62)})
        plan = plan.polymeter('x', meter=(3, 4), bars=4).harmony(['I', 'V'])
        plan = plan.require(harmony_at([0, 1, 2]) == ['I', 'V', 'I'])
        grid = plan.require(chord_tone_on_downbeat('x', grid='part'))
        both = grid.require(chord_tone_on_downbeat('x'))
        for propagate in (False, True):
            result = solve(grid, propagate=propagate, max_solutions=None)
            picked, = result.candidates
            self.assertEqual([midi(e) for e in picked.score['voices'][0]], [60, 60, 62, 60])
            self.assertFalse(solve(both, propagate=propagate).feasible)
        version = current(result.select(picked).commit())
        proof = replay_generator(version, None)
        self.assertIn('part_boundaries_and_chord_domains', proof['scope']['projected'])
        self.assertIn('part_downbeat_0_2_checked', proof['expected'])
        with TemporaryDirectory() as tmp:
            for changed in (False, True):
                score = deepcopy(picked.score)
                if changed:
                    score['voices'][0][2]['pitch'] = score['voices'][0][0]['pitch']
                args = grid, score, picked.harmony
                report = verify_plan(*args)
                self.assertEqual([r['slot'] for r in report['part_downbeats']], [0, 0, 1, 2])
                rows = [r for r in evidence_coverage(*args)['rules'] if r['rule']['kind'] == 'part_downbeat']
                self.assertEqual([r['truth'] for r in rows], [True, True, not changed, True])
                if os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit_generator(*args, Path(tmp)/f'Downbeat{changed}.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))

    def test_local_downbeat_pickup_and_expansion(self):
        from Services.Composer import chord_tone_on_downbeat, expand_ensemble
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 62)})
        rule = chord_tone_on_downbeat('x', grid='part')
        with self.assertRaisesRegex(ValueError, 'independent meter'):
            base.require(rule)
        with self.assertRaisesRegex(ValueError, 'grid'):
            chord_tone_on_downbeat('x', grid='other')
        for rest in (False, True):
            end = Rest(3) if rest else Note(60, 3)
            plan = base.polymeter('x', meter=(3, 4), bars=2, pickup=1, rhythms=[[Rest()], [end]])
            plan = plan.require(rule).ensemble({'x': 'violin'})
            result = solve(plan)
            self.assertEqual(result.feasible, not rest)
            if rest:
                continue
            candidate = result.candidates[0]
            expanded, _ = expand_ensemble(plan, candidate.score, candidate.harmony, {'y': ['flute']},
                                          doublings={'y': ('x', 1)})
            row, = expanded.candidates[0].evidence['part_downbeats']
            self.assertEqual((row['part'], row['bar'], row['start']), ('x', 1, [1, 1]))
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                plan.require(rule)

    def test_crossings_and_revision(self):
        plan = self.base.polymeter('bass', meter=(3, 4), bars=4)
        plan = plan.polymeter('lead', meter=(6, 8), bars=4, rhythms=[
            [Note(60, 3)], [Note([60, 62], 3, id='bridge')], [Rest(3)], [Note(Relative('degree', 1), 3)]])
        self.assertEqual(plan.part_boundaries('pad'), (0, 4, 8, 12))
        self.assertEqual(plan.part_boundaries('bass'), (0, 3, 6, 9, 12))
        self.assertEqual(plan.data['part_meters']['lead']['meters'], [[6, 8]] * 4)
        result = solve(plan, max_solutions=None)
        self.assertEqual({midi(c.score['voices'][0][1]) for c in result.candidates}, {60, 62})
        chosen = result.candidates[0]
        lead, bass, pad = chosen.score['voices']
        self.assertEqual([e['duration'] for e in lead], [[3, 1]] * 4)
        self.assertEqual([e['duration'] for e in bass], [[3, 1]] * 4)
        self.assertEqual([e['duration'] for e in pad], [[4, 1]] * 3)
        self.assertIsNone(lead[2]['pitch'])
        self.assertEqual(lead[1]['id'], 'bridge')
        bad = deepcopy(chosen.score)
        bad['voices'][1][0]['duration'], bad['voices'][1][1]['duration'] = [4, 1], [2, 1]
        report = verify_plan(plan, bad, chosen.harmony)
        self.assertIn(dict(kind='material', part='bass'), report['violations'])
        selection = result.select(chosen)
        project = json.loads(json.dumps(selection.commit()))
        version = current(project)
        self.assertEqual(Plan.restore(version['spec']['generator']['plan']).raw, plan.raw)
        self.assertEqual(replay_generator(version, None)['program'], 'passed')
        edit = selection.reopen(part='lead', beats=(3, 6), fields=['pitch'])
        revised = solve(edit, max_solutions=None)
        other = next(c for c in revised.candidates if midi(c.score['voices'][0][1]) != midi(lead[1]))
        child = current(revised.select(other).commit(project))
        self.assertEqual(replay_generator(child, version)['program'], 'passed')
        self.assertEqual(child['spec']['generator']['plan']['part_meters'], plan.data['part_meters'])

    def test_independent_changes_and_pickups(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 60), 'y': (48, 48)},
                    pickup=F(1, 2), meter_changes={2: (3, 4)})
        plan = base.polymeter('x', meter=(3, 8), bars=4, pickup=1, meter_changes={2: (5, 8)},
                              rhythms=[[Rest(1)], [F(1, 3), F(2, 3), F(1, 2)], None, [1, F(3, 2)]])
        self.assertEqual(plan.boundaries, (0, F(1, 2), F(9, 2), F(15, 2)))
        self.assertEqual(plan.part_boundaries('x'), (0, 1, F(5, 2), 5, F(15, 2)))
        self.assertEqual(plan.part_boundaries('y'), base.boundaries)
        restored = Plan.restore(json.loads(plan.raw))
        candidate, = solve(restored, max_solutions=None).candidates
        self.assertEqual([e['duration'] for e in candidate.score['voices'][0]],
                         [[1, 1], [1, 3], [2, 3], [1, 2], [5, 2], [1, 1], [3, 2]])
        self.assertEqual(verify_plan(restored, candidate.score, candidate.harmony)['status'], 'passed')
        for old in (self.base, base):
            self.assertNotIn('part_meters', old.data)
            self.assertEqual(Plan.restore(old.data).raw, old.raw)

    def _delivery(self, plan):
        result = solve(plan, max_solutions=1)
        return freeze(result.select(result.candidates[0]).commit())

    def test_xml_score_and_parts(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 60), 'y': (48, 48)},
                    pickup=F(1, 2), meter_changes={2: (3, 4)})
        plan = base.polymeter('x', meter=(3, 8), bars=4, pickup=1, meter_changes={2: (5, 8)},
                              rhythms=[[Rest(1)], [F(1, 3), F(2, 3), F(1, 2)], None, [1, F(3, 2)]])
        files = self._delivery(plan)
        xml = files['score.musicxml']
        score, grids = read_with_part_meters(xml)
        self.assertEqual(score, decode_score(xml, 'musicxml'))
        self.assertEqual(grids, [plan.data['part_meters']['x'], {key: base.data[key] for key in grids[0]}])
        for i, grid in enumerate(grids):
            part = files[f'part-{i+1}.musicxml']
            self.assertNotIn(b'non-controlling', part)
            line, maps = read_with_part_meters(part)
            self.assertEqual(maps, [grid])
            self.assertEqual(line['voices'], [score['voices'][i]])
        root = ET.fromstring(xml)
        self.assertEqual([len(p) for p in root.findall('part')], [4, 3])
        self.assertEqual(len(root.findall("part/measure[@implicit='yes']")), 2)
        root.find('part/measure/attributes/time/beat-type').text = '16'
        with self.assertRaisesRegex(ValueError, 'pickup'):
            decode_score(ET.tostring(root), 'musicxml')

    def test_xml_independent_bars_with_equal_counts(self):
        plan = self.base.polymeter('bass', meter=(3, 4), bars=3, pickup=2, meter_changes={1: (5, 4)})
        files = self._delivery(plan)
        parts = ET.fromstring(files['score.musicxml']).findall('part')
        self.assertEqual([p[0].get('implicit') for p in parts], [None, 'yes', None])
        self.assertEqual([p[1].get('non-controlling') for p in parts], ['yes'] * 3)
        voices = decode_score(files['score.musicxml'], 'musicxml')['voices']
        self.assertEqual([[e['duration'][0] for e in line] for line in voices], [[4]*3, [2, 5, 5], [4]*3])
        _, grids = read_with_part_meters(files['part-2.musicxml'])
        self.assertEqual(grids, [plan.data['part_meters']['bass']])
        reports = json.loads(files['projection.json'])
        self.assertIn('part_meters', reports['musicxml']['checked'])
        self.assertNotIn('part_meters', reports['musicxml']['losses'])
        for fmt in ('midi', 'lilypond'):
            self.assertTrue({'part_meters', 'pickup'} <= set(reports[fmt]['losses']))

    def test_legacy_exchange_bytes(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 60), 'y': (48, 48)},
                    pickup=F(1, 2), meter_changes={2: (3, 4)})
        files = self._delivery(base)
        expected = {
            'score.musicxml': 'cf95c91ef0af5c804ea11390e41ca0ba42351bac6b1318b4f24c365593d6f2d3',
            'part-1.musicxml': 'f5ecbd09aff94a0f0ac24eb498133deb8c0ac189c7f44e0b4c1acad98d5b9702',
            'part-2.musicxml': '735ff2ec37410a5a6d2ce2290fbd387675c4355e064b22aa0672d3230b0c470f',
            'score.mid': '08e6ec4b6b56292e4bc7a1f3bb864c4d4ca4875bb3cbdb43b05d82bb09b9cb0c',
            'score.lilypond': '072b5d0abb4f6f24fae84459bd62e8b2bc5bcaed043b6eb3f7290d0744b1e078',
        }
        self.assertEqual({name: sha256(files[name]).hexdigest() for name in expected}, expected)
        self.assertNotIn(b'part_meters', files['projection.json'])

    def test_invalid_and_conflicting_material(self):
        args = dict(meter=(3, 4), bars=4)
        for update in (dict(bars=0), dict(bars=3), dict(meter=(0, 4)), dict(meter_changes={4: (3, 4)}),
                       dict(meter_changes={0: (3, 4)}), dict(pickup=3), dict(pickup=0), dict(rhythms=[]),
                       dict(rhythms=[[4], [2], [3], [3]]), dict(rhythms=[[0, 3], None, None, None])):
            with self.subTest(update=update), self.assertRaises(ValueError):
                self.base.polymeter('lead', **{**args, **update})
        with self.assertRaises(ValueError):
            self.base.polymeter('missing', **args)
        grammar = Grammar.bar(4, [[1, 'C(4)']])
        for add in (lambda p: p.line('lead', [Note(60, 12)]), lambda p: p.rhythm('lead', [[4]]),
                    lambda p: p.rhythm_map('lead', [[[4]]] * 3), lambda p: p.texture('lead', 'B', 'silent'),
                    lambda p: p.propose('lead', grammar, hard=True), lambda p: p.polymeter('lead', **args)):
            with self.assertRaises(ValueError):
                add(self.base).polymeter('lead', **args)
            with self.assertRaises(ValueError):
                add(self.base.polymeter('lead', **args))

    def test_restore_recomputes_grid_and_line(self):
        plan = self.base.polymeter('lead', meter=(3, 4), bars=4)
        for key, value in (('meters', [[2, 4]] * 4), ('pickup', [1, 2]), ('boundaries', [[0, 1], [12, 1]])):
            data = plan.data
            data['part_meters']['lead'][key] = value
            with self.assertRaises(ValueError):
                Plan.restore(data)
        data = plan.data
        line = data['lines']['lead']
        line[0]['duration'], line[1]['duration'] = [2, 1], [4, 1]
        with self.assertRaises(ValueError):
            Plan.restore(data)
        for update in (dict(lines={}), dict(version=1), dict(part_meters={}), dict(rhythms={'lead': []})):
            with self.assertRaises(ValueError):
                Plan.restore({**plan.data, **update})
