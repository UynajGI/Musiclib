from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from Services.Composer import build_score, current, empty_spec, generate, parallel_perfect_rule, release, verify


class Parallel(unittest.TestCase):
    def setUp(self):
        self.score = build_score([[76,76],[54,59],[47,52],[36,36]])
        self.eid = self.score['voices'][1][1]['id']
        self.meter = dict(id='meter',value=[2,4])
        self.form = dict(id='form',segments=[dict(id=str(i), start=[i,1],end=[i+1,1]) for i in range(2)])

    def test_backends(self):
        for backend in ('rule','constraint','probability'):
            for profile in ('palestrina','chorale'):
                spec = empty_spec(rules=[self.form,self.meter,parallel_perfect_rule(profile)],
                                  voicing_domain=[{}, {self.eid:60},{self.eid:62}])
                project = generate(material=self.score,spec=spec,count=1,seed=17,backend_name=backend)
                version = current(project)
                record = version['operation']['candidates'][0]['decisions']['search']
                self.assertEqual(record['best_explored'],[1,2])
                first = record['rows'][0]
                if profile=='palestrina':
                    self.assertEqual(first['violations'][0]['voices'], [1,2])
                    self.assertEqual(first['violations'][0]['start'], [1,1])
                    self.assertNotEqual(version['score'],self.score)
                else:
                    self.assertEqual(first['violations'],[])
                    self.assertEqual(first['exact_cost'],[3,1])
                with tempfile.TemporaryDirectory() as tmp:
                    archive = Path(tmp)/'delivery.zip'
                    release.package(project,archive)
                    self.assertEqual(release.replay(archive,None)['status'],'package-integrity-passed')

    def test_boundary_lock_and_weight(self):
        rule = parallel_perfect_rule('palestrina')
        spec = empty_spec(rules=[self.form,self.meter,rule],voicing_domain=[{}, {self.eid:60}])
        with self.assertRaisesRegex(ValueError,'budget_exhausted'):
            generate(material=self.score,spec=spec,width=1)
        locked = deepcopy(spec)
        locked['controls']['locked'].append(dict(id='return',target=dict(event_id=self.eid),
            properties=dict(pitch=self.score['voices'][1][1]['pitch']),source=dict(kind='locked return')))
        with self.assertRaisesRegex(ValueError,'infeasible_in_domain'):
            generate(material=self.score,spec=locked)
        spec['rules'][-1].update(severity='soft',weight=[1,3])
        report = verify(self.score,spec)
        self.assertEqual(report['preference_costs'][0]['exact_cost'],[1,3])
        self.assertEqual(report['status'],'passed')
