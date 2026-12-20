import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import digest
from Services.Benchmark.v3.bank import item, synthetic
from Services.Benchmark.v3.controls import inject
from Services.Benchmark.v3.rule_evidence import verify_rules
from Services.Composer.composer import build_score


class FormalTest(unittest.TestCase):
    def test_range_cases(self):
        sources = synthetic(20,315)
        source = next(r for r in sources if r['split']=='dev' and r['level']=='L1')
        control = item(dict(source, kind='constrained_generation'))
        reference = item(next(r for r in sources if r['split']=='reference' and r['level']=='L1'))
        tasks = {t['task_id']:t for t in (control,reference)}
        legal = source['score']
        upper = control['input']['register'][1]
        missing = deepcopy(legal)
        del missing['voices'][0][0]['pitch']
        silent = build_score([[dict(e,pitch=None) for e in legal['voices'][0]]])
        scores = dict(legal=legal, violation=inject(legal,[3],upper+1), boundary=inject(legal,[3],upper),
                      missing=missing, outside=silent)
        cases = [dict(rule='range',kind=k,id=source['id'],score=digest(v)) for k,v in scores.items()]
        lookup = {digest(v):v for v in scores.values()}
        result = verify_rules(tasks,dict(rule_cases=cases),lookup)
        self.assertEqual(result['status'],'通过',result)
        self.assertEqual(result['metrics']['matched'],5)
        self.assertEqual(verify_rules(tasks,dict(rule_cases=cases[:-1]),lookup)['status'],'证据不足')
        changed = [dict(c,score=digest(legal)) if c['kind']=='boundary' else c for c in cases]
        self.assertEqual(verify_rules(tasks,dict(rule_cases=changed),lookup)['status'],'未通过')
        lookup[digest(legal)] = scores['violation']
        self.assertEqual(verify_rules(tasks,dict(rule_cases=cases),lookup)['status'],'未通过')
