import json
import unittest
from collections import Counter
from copy import deepcopy

from Services.Benchmark.benchmark import digest
from Services.Benchmark.v3.acceptance import retest_request
from Services.Benchmark.v3.p1_roster import identical_events, iter_assignments, plan_retest, registered_models
from Services.Benchmark.v3.private import assignments


class RetestPlanTest(unittest.TestCase):
    def setUp(self):
        self.items = [dict(id=f'i{i}', source=f'w{i}', parent=f'p{i}', scale='melody',
                           form='reference' if i < 5 else 'target') for i in range(7)]
        self.anchors = ['i0', 'i1', 'i2']
        self.models = [dict(lineage=f'm{i}', weights=f'wgt{i}', family=family,
                            role='calibration' if i < 3 else 'validation', deterministic=i % 2 == 0,
                            pretraining='none', adapter='builtin', format='ScoreData', license='project',
                            configuration='locked', kind='learned', track='raw', exposure='verified')
                       for i, family in enumerate(('a', 'a', 'b', 'c', 'd'))]

    def plan(self, **options):
        return plan_retest(self.models, self.items, self.anchors, required_calibration=10,
                           required_validation=2, **options)

    def test_registration_and_counts(self):
        plan = self.plan()
        self.assertNotIn('retest_seeds', self.models[1])
        self.models.reverse()
        self.assertEqual(plan, self.plan())
        self.assertEqual(plan['scored'], dict(reference=2, target=2))
        self.assertEqual(plan['family_lineages']['calibration'], {'a': 2, 'b': 1})
        self.assertEqual(plan['calls'], dict(primary=35, retest=35, sampling=112, total=182, deterministic_pairs=21))
        resources = plan['resources']
        self.assertEqual(resources['lineages_per_item']['calibration'], dict(required=10, available=3, short=7))
        self.assertEqual(resources['lineages_per_item']['validation']['short'], 0)
        self.assertEqual(resources['families']['validation']['short'], 0)
        self.assertEqual(resources['parallel_validation_families']['short'], 1)
        self.assertEqual(resources['target_design']['short'], 398)
        self.assertEqual(resources['sources']['reference']['available'], 2)
        self.assertEqual(resources['families']['calibration']['short'], 2)
        self.assertEqual(plan['groups'], dict(
            calibration=dict(independent_families=2, independent_lineages=3, primary_observations=21),
            validation=dict(independent_families=2, independent_lineages=2, primary_observations=14)))
        self.assertEqual(self.plan(samples=8)['resources'], resources)
        self.assertEqual(self.plan(samples=8)['groups'], plan['groups'])
        stochastic = deepcopy(self.models)
        for model in self.models:
            model['deterministic'] = True
        self.assertEqual(self.plan()['groups'], plan['groups'])
        self.assertEqual(self.plan()['resources'], resources)
        self.models = stochastic
        records = [dict(id=i['id'], work=i['source'], parent=i['parent'], split=i['form']) for i in self.items]
        registered = list(registered_models(json.loads(json.dumps(plan))))
        self.assertEqual(assignments(records, registered), self.items)
        self.assertEqual(plan_retest(registered, self.items, self.anchors, required_calibration=10,
                                     required_validation=2), plan)

    def test_retest_request_compatibility(self):
        plan = self.plan(samples=6, seed=13)
        models = {m['lineage']: m for m in registered_models(plan)}
        calls = list(iter_assignments(plan))
        self.assertEqual(len(calls), plan['calls']['total'])
        self.assertEqual(len({(c['lineage'], c['id'], c['round'], c['draw']) for c in calls}), len(calls))
        for purpose in ('primary', 'retest', 'sampling'):
            self.assertEqual(sum(c['purpose'] == purpose for c in calls), plan['calls'][purpose])
        self.assertEqual({(c['role'], c['id']) for c in calls if c['anchor']},
                         {(r, i) for r in ('calibration', 'validation') for i in self.anchors})
        seeds = set()
        rounds = Counter()
        for call in calls:
            model = models[call['lineage']]
            self.assertEqual(call['primary_observation'], call['round'] == 1 and call['draw'] == 1)
            self.assertEqual(call['model'], digest(model))
            rounds[call['lineage'], call['id'], call['round']] += 1
            if call['draw'] == 1:
                self.assertEqual(call['purpose'], 'primary' if call['round'] == 1 else 'retest')
            else:
                self.assertEqual(call['purpose'], 'sampling')
            if model['deterministic']:
                self.assertIsNone(call['sample_seed'])
                self.assertEqual(call['compare_events'], call['round'] == 2)
                continue
            seed = model['retest_seeds'][call['round']-1][call['draw']-1]
            actual = retest_request({}, seed, len(self.items), model['assigned'].index(call['id']))
            self.assertEqual(call['sample_seed'], actual['sample_seed'])
            self.assertNotIn(call['sample_seed'], seeds)
            seeds.add(call['sample_seed'])
        self.assertEqual(rounds, {(m['lineage'], i['id'], r): 1 if m['deterministic'] else 6
                                  for m in models.values() for i in self.items for r in (1, 2)})

    def test_invalid_models_and_families(self):
        original = self.models[-1]
        for patch in (dict(lineage='m0'), dict(weights='wgt0'), dict(role='other'), dict(family='a'),
                      dict(family='all'), dict(kind='control'), dict(track='sampling'), dict(exposure='unknown'),
                      dict(pretraining=' '), dict(deterministic=1), dict(assigned=['i0']), dict(unsupported=['i0']),
                      dict(retest_seeds=[[], []]), dict(deterministic=False, retest_seeds=[[0]*5]*2)):
            self.models[-1] = dict(original, **patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.plan()
        self.models = self.models[:3]
        with self.assertRaisesRegex(ValueError, 'family groups'):
            self.plan()

    def test_source_isolation_and_anchors(self):
        original = self.items[-1]
        for patch in (dict(source='w0'), dict(id='i0'), dict(parent='p0'), dict(source_group='w0'),
                      dict(scale='other'), dict(form='dev'), dict(source_split='train'), dict(source='')):
            self.items[-1] = dict(original, **patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.plan()
        self.items[-1] = original
        for anchors in (['i0', 'i1'], ['i0', 'i0', 'i2'], ['i0', 'i1', 'i5'], ['i0', 'i1', 'i2', 'i3']):
            self.anchors = anchors
            with self.subTest(anchors=anchors), self.assertRaises(ValueError):
                self.plan()

    def test_registration_drift(self):
        for options in (dict(samples=4), dict(samples=5.0), dict(seed=-1), dict(seed=True)):
            with self.subTest(options=options), self.assertRaises(ValueError):
                self.plan(**options)
        plan = self.plan()
        plan['roster'][1]['retest_seeds'][1][0] = 0
        with self.assertRaisesRegex(ValueError, 'binding'):
            next(iter_assignments(plan))

    def test_deterministic_comparison(self):
        first = dict(request='same', status='returned', score=dict(voices=[[dict(id='e1'), dict(id='e2')]]))
        repeat = deepcopy(first)
        repeat['cpu_ns'] = 20
        self.assertTrue(identical_events(first, repeat))
        repeat['score']['voices'][0].reverse()
        self.assertFalse(identical_events(first, repeat))
        for row in (dict(first, request='other'), dict(first, status='timeout', score=None)):
            with self.assertRaises(ValueError):
                identical_events(first, row)
