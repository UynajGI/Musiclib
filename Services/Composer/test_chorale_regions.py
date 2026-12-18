import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import Note, Plan, build_score, generator_certificate, solve, verify_plan


PARTS = {'s': (60, 79), 'a': (55, 74), 't': (48, 67), 'b': (40, 60)}


def chorale_region_plan():
    plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)], parts=PARTS)
    return plan.progression([(2, 'I'), (1, 'V7'), (1, 'I')], keys={'B': 'G major'},
                            cadence='perfectAuthentic', chorale=True)


def _scores():
    def score(second, dominant_s, dominant_t, final_t):
        return build_score([
            [dict(pitch=72, duration=[1, 2]), dict(pitch=second, duration=[3, 2]), dominant_s, 67],
            [dict(pitch=60, duration=[3, 1]), 59],
            [dict(pitch=52, duration=[2, 1]), dominant_t,
             dict(pitch=55, duration=[1, 2]), dict(pitch=final_t, duration=[1, 2])],
            [dict(pitch=48, duration=[2, 1]), 50, 43],
        ])

    yield 'held_alto', score(67, 66, 57, 50), None
    yield 'reattacked_soprano', score(72, 69, 54, 50), None
    yield 'opening_doubling', score(64, 66, 57, 50), 'distribution'
    yield 'opening_nonchord', score(65, 66, 57, 50), 'chord_tone'
    yield 'opening_rest', score(None, 66, 57, 50), 'chorale_duration'
    yield 'parallel_fifths_at_key_change', score(67, 69, 54, 50), 'voice_leading'
    yield 'closing_doubling', score(67, 66, 57, 59), 'distribution'


def chorale_region_audit_cases():
    plan = chorale_region_plan()
    for _, score, _ in _scores():
        yield plan, score, ['I', 'V7', 'I']


def _search_plan(plan):
    return (plan.line('s', [Note(72, (1, 2)), Note([64, 65, 67], (3, 2)), Note(66), Note(67)])
            .line('a', [Note(60, 3), Note(59)])
            .line('t', [Note(52, 2), Note(57), Note(55, (1, 2)), Note([50, 59], (1, 2))])
            .line('b', [Note(48, 2), Note(50), Note(43)]))


class ChoraleRegions(unittest.TestCase):
    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_region_kernel(self):
        from Services.Composer import audit_generator
        with TemporaryDirectory() as directory:
            for i, args in enumerate(chorale_region_audit_cases()):
                with self.subTest(index=i):
                    audit_generator(*args, Path(directory) / f'Region{i}.lean', Path(os.environ['COMPOSER_LEAN_ROOT']))

    def check_scores(self, plan, harmony):
        for name, score, violation in _scores():
            with self.subTest(case=name):
                report = verify_plan(plan, score, harmony)
                kinds = {v['kind'] for v in report['violations']}
                if violation:
                    self.assertIn(violation, kinds)
                else:
                    self.assertEqual(kinds, set())
                cert = generator_certificate(plan, score, harmony)
                theorem = cert['source'].split('theorem chorale_checked', 1)[1].split(':= by', 1)[0]
                self.assertTrue(theorem.rstrip().endswith('= false' if violation else '= true'))

    def test_explicit_windows_in_g_major(self):
        # C 大调的 I 在 G 大调中为 IV，可用同一份实谱独立核对每个发声窗口。
        base = Plan(key='G major', meter=(2, 4), sections=[('A', 1), ('B', 1)], parts=PARTS)
        slots = [((1, 2), 'IV'), ((3, 2), 'IV'), (1, 'V7'), ((1, 2), 'I'), ((1, 2), 'I')]
        plan = base.progression(slots, chorale=True)
        self.check_scores(plan, [symbol for _, symbol in slots])
        self.assertEqual(len(solve(_search_plan(plan), max_solutions=None).candidates), 1)

    def test_region_evidence(self):
        from Services.Composer import evidence_coverage
        for i, args in enumerate(chorale_region_audit_cases()):
            coverage = evidence_coverage(*args)
            row, = [r for r in coverage['rules'] if r['rule']['id'] == 'chorale']
            self.assertEqual(row['declaration'], 'chorale_checked')
            self.assertEqual(row['truth'], i < 2)
            windows = row['instances'][0]['windows']
            self.assertEqual([w['slot'] for w in windows], [0, 0, 1, 2, 2])
            self.assertEqual(windows[1]['events'][1], windows[2]['events'][1])
            self.assertEqual([w['key'] for w in windows], ['C major'] * 2 + ['G major'] * 3)

    def test_regions_and_subdivided_final_cadence(self):
        self.check_scores(chorale_region_plan(), ['I', 'V7', 'I'])

    def test_held_note_across_enharmonic_keys(self):
        plan = Plan(key='F# major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts=PARTS)
        plan = plan.progression([(1, 'I'), (1, 'I')], keys={'B': 'Gb major'}, chorale=True)
        for part, key in zip('atb', (61, 58, 42)):
            plan = plan.line(part, [Note([key]), Note([key])])
        fixed = solve(plan.line('s', [Note(66), Note(66)]))
        self.assertFalse(fixed.feasible)
        self.assertIn('spelling', {v['kind'] for r in fixed.record['complete'] for v in r['violations']})
        split = solve(plan.line('s', [Note([66]), Note([66])]))
        self.assertTrue(split.feasible)
        self.assertEqual([e['pitch']['letter'] for e in split.candidates[0].score['voices'][0]], ['F', 'G'])
        held = solve(plan.line('s', [Note(66, 2)]))
        self.assertFalse(held.feasible)
        self.assertIn('spelling', {r['rule'] for r in held.record['deletions']})

    def test_strict_search(self):
        plan = _search_plan(chorale_region_plan())
        for propagate in (False, True):
            with self.subTest(propagate=propagate):
                candidate, = solve(plan, propagate=propagate, max_solutions=None).candidates
                self.assertEqual(candidate.harmony, ['I', 'V7', 'I'])
                _, reference, _ = next(_scores())
                for actual, expected in zip(candidate.score['voices'], reference['voices'], strict=True):
                    self.assertEqual([(e['pitch'], e['duration']) for e in actual],
                                     [(e['pitch'], e['duration']) for e in expected])
                self.assertFalse(verify_plan(plan, candidate.score, candidate.harmony)['violations'])
