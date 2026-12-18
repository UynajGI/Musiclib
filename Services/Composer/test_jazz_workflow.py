from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from examples import composer_jazz as jazz
from Services.Composer import Plan, read_project, recheck, solve, verify_plan, write_project


class JazzWorkflow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.project = jazz.run(17)

    def test_generation_and_locked_completion(self):
        plan = jazz.composition(17, (3, 1), (3, 1), None)
        self.assertNotIn('lead', plan.data['lines'])
        self.assertFalse(plan.data['locks'])
        result = jazz.choose(plan, 17, 2).result
        first, second = result.candidates
        self.assertNotEqual(first.score['voices'][0], second.score['voices'][0])
        self.assertEqual(first.harmony, ['II7', 'V7', 'I7'])
        source = first.score['voices'][2]
        for version in self.project['versions']:
            self.assertEqual(version['score']['voices'][2], source)
        alternate = jazz.run(23, bass=(50, 43, 48), direction=1, melody_weights=(1, 6), piano_weights=(1, 6))
        for version in alternate['versions']:
            self.assertEqual(list(map(jazz.midi, version['score']['voices'][2])), [50, 43, 48])
        middle = jazz.bars(alternate['versions'][-1]['score']['voices'][0])[1]
        self.assertEqual(jazz.midi(middle[-1]) - jazz.midi(middle[-2]), 1)

    def test_local_replacements_after_reload(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / 'jazz.json'
            write_project(self.project, path)
            project = read_project(path)
        jazz.check_project(project)
        first, second, third = project['versions']
        for parent, child, part in ((first, second, 'lead'), (second, third, 'piano')):
            frozen = child['spec']['generator']
            plan = Plan.restore(frozen['plan'])
            self.assertEqual(frozen['harmony'], ['II7', 'V7', 'I7'])
            self.assertEqual(plan.data['locks'], {'bass': ['duration', 'onset', 'pitch', 'rest']})
            self.assertEqual(plan.data['edit']['windows'], [dict(part=part, start=[4, 1], end=[8, 1],
                                                               fields=['duration', 'onset', 'pitch', 'rest'])])
            self.assertEqual(recheck(plan, child['score'], frozen['harmony'])['report'], frozen['evidence'])
            for name, old, new in zip(('lead', 'piano', 'bass'), parent['score']['voices'],
                                      child['score']['voices'], strict=True):
                if name != part:
                    self.assertEqual(old, new)
                    continue
                a, b = jazz.bars(old), jazz.bars(new)
                self.assertEqual(a[::2], b[::2])
                self.assertNotEqual([e['duration'] for e in a[1]], [e['duration'] for e in b[1]])
        lead, piano, _ = third['score']['voices']
        lick = jazz.bars(lead)[1]
        self.assertEqual([e['duration'] for e in lick], [[1, 1], [1, 2], [1, 2], [2, 1]])
        self.assertEqual(jazz.midi(lick[-1]) - jazz.midi(lick[-2]), -1)
        self.assertIn(jazz.midi(lick[-1]) % 12, (7, 11, 2, 5))
        for bar, (a, b) in zip(jazz.bars(piano), ((53, 60), (59, 53), (52, 59)), strict=True):
            expected = [a, b] if len(bar) == 2 else [a, None, None, b] * 2
            self.assertEqual(list(map(jazz.midi, bar)), expected)

    def test_distribution_on_realized_bars(self):
        def counts(melody, piano):
            approaches = halves = 0
            for seed in range(10):
                plan = jazz.composition(seed, melody, piano, (38, 43, 36))
                candidate = jazz.choose(plan, seed, 1).candidate
                lead, comp, low = candidate.score['voices']
                self.assertEqual(list(map(jazz.midi, low)), [38, 43, 36])
                self.assertEqual(candidate.harmony, ['II7', 'V7', 'I7'])
                for bar in jazz.bars(lead):
                    if len(bar) == 3:
                        self.assertEqual(jazz.midi(bar[-1]) - jazz.midi(bar[-2]), 1)
                        approaches += 1
                halves += sum(len(bar) == 2 for bar in jazz.bars(comp))
            return approaches, halves

        high, low = (9, 1), (1, 9)
        approaches, halves = counts(high, high)
        plain, same_piano = counts(low, high)
        same_lead, syncopated = counts(high, low)
        self.assertEqual((approaches, halves), (same_lead, same_piano))
        self.assertGreater(approaches, plain)
        self.assertGreater(halves, syncopated)

    def test_conflicting_material_and_tampering(self):
        plan = jazz.composition(17, (3, 1), (3, 1), (38, 42, 36))
        result = solve(plan, seed=17, max_solutions=1)
        self.assertFalse(result.feasible)
        self.assertEqual(result.record['status'], 'infeasible_in_domain')
        _, second, third = self.project['versions']
        for version, voice, index, delta, kind in ((second, 0, 2, -2, 'phrase'), (third, 1, 0, 1, 'resolution'),
                                                  (third, 2, 0, 1, 'edit_lock')):
            with self.subTest(kind=kind):
                score = deepcopy(version['score'])
                frozen = version['spec']['generator']
                jazz.bars(score['voices'][voice])[1][index]['pitch']['alter'] += delta
                report = verify_plan(Plan.restore(frozen['plan']), score, frozen['harmony'])
                self.assertIn(kind, {v['kind'] for v in report['violations']})
        frozen = third['spec']['generator']
        wrong = verify_plan(Plan.restore(frozen['plan']), third['score'], ['II7', 'IV7', 'I7'])
        self.assertIn('edit_harmony', {v['kind'] for v in wrong['violations']})


if __name__ == '__main__':
    unittest.main()
