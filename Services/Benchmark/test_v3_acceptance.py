import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import digest
from Services.Benchmark.v3.bank import item, synthetic
from Services.Benchmark.v3.controls import inject
from Services.Benchmark.v3.rule_evidence import verify_rules
from Services.Composer.composer import build_score


class FormalTest(unittest.TestCase):
    def test_linked_forms_exclude_scored_anchors(self):
        from Services.Benchmark.v3.parallel_forms import parallel_forms
        from Services.Benchmark.v3.simulate import generate
        y, *_ = generate(3041, 160, 23, 'rasch', 'normal')
        roster = [dict(lineage=i, role='calibration' if i<130 else 'validation',
                       family='cal' if i<130 else str(i%3)) for i in range(160)]
        items = list(range(23))
        settings = dict(anchors=[2,6,8], model='rasch', nodes=61)
        rows = [dict(lineage=i,id=j,work=j,form='reference' if j<13 else 'target',
                     audit=dict(success=int(v))) for i,line in enumerate(y) for j,v in enumerate(line)]
        def compare():
            return parallel_forms(rows,roster,settings,items,100,312)
        report = compare()
        self.assertEqual(report['scored_items'], [10,10])
        self.assertEqual(report['families'], 3)
        self.assertEqual(report['validation'], 30)
        self.assertEqual(report['link']['scale'], 1.)
        self.assertIsNotNone(report['ci'])
        for r in rows:
            if r['lineage']>=130 and r['id'] in settings['anchors']:
                r['audit']['success'] ^= 1
        self.assertEqual(compare(),report)
        two_families = [m for m in roster if m['family']!='2']
        self.assertIsNone(parallel_forms(rows,two_families,settings,items,100,312))

        for r in rows:
            if r['id']==21:
                r['work']=0
        self.assertIsNone(compare())

    def test_controls_reject_relabeling(self):
        from Services.Benchmark.v3.acceptance import robustness
        from Services.Benchmark.v3.controls import degenerates
        source = next(r for r in synthetic(20,315) if r['split']=='dev')
        task = item(dict(source, kind='constrained_generation'))
        tasks = {source['id']:task}
        cases = [dict(id=source['id'], kind=k, legal=source['score'], changed=s)
                 for k, _, s in degenerates(source,task)]
        forged = [dict(c,changed=cases[0]['changed']) for c in cases]
        report, _ = robustness(tasks, forged)
        self.assertEqual(report['status'], '未通过')
        self.assertEqual(report['metrics']['counts'], {'silence':1})
        self.assertEqual(len(report['failures']), 9)
        report, _ = robustness(tasks, cases[:5]+[cases[7]])
        self.assertEqual(report['failures'], [])
        self.assertEqual(sum(report['metrics']['counts'].values()),6)
        self.assertEqual(robustness(tasks,cases[8:])[0]['status'], '未通过')
        edit = item(dict(source,kind='local_edit'))
        report, _ = robustness({source['id']:edit}, cases[5:7])
        self.assertEqual(report['failures'], [])
        self.assertEqual(report['metrics']['counts'], {'copy':1,'outside':1})

    def test_independent_unseen_controls(self):
        from Services.Benchmark.v3.acceptance import robustness
        from Services.Benchmark.v3.bank import score_response
        from Services.Benchmark.v3.degeneration import registration_for
        selected = [dict(r, kind='constrained_generation', level='L1') for r in synthetic(20, 315)
                    if r['split'] == 'ood']
        tasks = {r['id']:item(r) for r in selected}
        cases = [dict(id=r['id'], work=r['work'], legal=r['score'], changed=inject(r['score'], [3], 100),
                      events=[r['score']['voices'][0][3]['id']], kind='displaced', reason='single displaced note')
                 for r in selected]
        first = cases[0]
        task = tasks[first['id']]
        first['changed'] = next(s for p in range(55, 77) if (s := inject(first['legal'], [3], p)) != first['legal']
                                and score_response(task, s)['success'])
        package = dict(maker='external', cases=cases)
        def register(data):
            return registration_for(data, ['developer'])
        frozen = register(package)
        report, _ = robustness(tasks, [], frozen, package)
        self.assertEqual(report['metrics']['ood']['n'], 2)
        self.assertEqual(report['metrics']['ood']['estimate'], .5)
        self.assertEqual(report['failures'], ['false acceptance interval'])
        with self.assertRaises(ValueError):
            robustness(tasks, [first])
        with self.assertRaises(ValueError):
            register(dict(package, maker=' Developer '))
        with self.assertRaises(ValueError):
            robustness(tasks, [], frozen, dict(package, cases=[first]))
        with self.assertRaises(ValueError):
            robustness(tasks, [], dict(frozen, scorer='changed'), package)
        silence = build_score([[dict(e, pitch=None) for e in first['legal']['voices'][0]]])
        for bad in ([first, first], [dict(first, work='other')], [dict(first, events=[])],
                    [dict(first, changed=silence)], [dict(first, legal=cases[1]['legal'])]):
            altered = dict(package, cases=bad)
            with self.assertRaises(ValueError):
                robustness(tasks, [], register(altered), altered)

    def test_exact_interval_boundaries(self):
        from Services.Benchmark.v3.human import proportion
        from Services.Benchmark.v3.registry import REGISTRY
        thresholds = REGISTRY['thresholds']
        for n in (35,36):
            lower = proportion(n,n)['ci'][0]
            self.assertAlmostEqual(lower, .025**(1/n))
            self.assertEqual(lower>=thresholds['sensitivity_lower'], n==36)
            self.assertEqual(lower>=thresholds['specificity_lower'], n==36)
        for n in (71,72):
            upper = proportion(0,n)['ci'][1]
            self.assertAlmostEqual(upper, 1-.025**(1/n))
            self.assertEqual(upper<=thresholds['false_accept_upper'], n==72)
        self.assertIsNone(proportion(0,0)['ci'])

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
