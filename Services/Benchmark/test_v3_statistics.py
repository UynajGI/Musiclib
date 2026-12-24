import unittest

import numpy as np

from Services.Benchmark.v3.calibration import analyze, connected, leave_one_out, matrix
from Services.Benchmark.v3.simulate import generate
from Services.Benchmark.v3.statistics import adjust, crossed, icc, link, power


class StatisticsTest(unittest.TestCase):
    def test_prediction_excludes_target(self):
        y, _, _, _ = generate(5, 120, 14, 'rasch', 'normal')
        models = [dict(lineage=str(i), family=str(i//30), kind='learned', format='json', adapter='own',
                       role='calibration' if i < 90 else 'validation') for i in range(len(y))]
        items = [dict(id=str(i), source=str(i), parent=str(i), scale='s', form='reference' if i < 7 else 'target')
                 for i in range(y.shape[1])]
        outcomes = {(str(i), str(j)): int(v) for i, row in enumerate(y) for j, v in enumerate(row)}
        for m in models[105:]:
            m['family'] = '4'
        first = analyze(models, items, outcomes, 50, 1)
        self.assertEqual(set(first['fits']['rasch']['prediction']), {'3','4'})
        for i in range(90, 120):
            for j in range(7, 14):
                outcomes[str(i), str(j)] = 1-outcomes[str(i), str(j)]
        second = analyze(models, items, outcomes, 50, 1)
        for model in ('rasch', '2pl'):
            a, b = first['fits'][model], second['fits'][model]
            self.assertEqual(a['validation'], b['validation'])
            self.assertEqual(a['b'], b['b'])
            self.assertNotEqual(a['prediction'], b['prediction'])
        self.assertEqual(analyze(models[:2], items, {k:v for k,v in outcomes.items() if int(k[0])<2}, 50, 1)['status'], 'insufficient')
        with self.assertRaises(ValueError):
            matrix(models+[models[0]], items, outcomes)
        with self.assertRaises(ValueError):
            matrix(models, items+[items[0]], outcomes)
        from Services.Benchmark.v3.evidence import evaluate
        for j in range(14):
            outcomes['90' if j < 7 else '91', str(j)] = 'planned'
        report = analyze(models, items, outcomes, 50, 1)
        for model, fit in report['fits'].items():
            rows = fit['validation']
            self.assertEqual(rows[0]['reference_n'], 0)
            self.assertEqual(rows[1]['target_n'], 0)
            self.assertIsNotNone(rows[1]['theta'])
            settings = dict(model=model, models=90, items=14)
            evidence = evaluate(report, None, dict(complete=False, alerts={}), settings)
            info = evidence['checks']['information']['evidence']
            self.assertEqual(sum(info['held_counts']), 28)
            self.assertEqual(info['held_target_n'], sum(row['target_n'] for row in rows[2:]))
            self.assertEqual(info['held_target_n'], sum(v['delta']['n'] for v in fit['prediction'].values()))
        models[-1]['family'] = '0'
        with self.assertRaises(ValueError):
            matrix(models, items, outcomes)

    def test_registered_prediction_families(self):
        from Services.Benchmark.v3.evidence import evaluate, prediction_power
        y, *_ = generate(713, 1800, 16, 'rasch', 'normal')
        models = [dict(lineage=str(i), family='train' if i < 600 else str((i-600)//300),
                       kind='learned', format='json', adapter='own',
                       role='calibration' if i < 600 else 'validation') for i in range(len(y))]
        items = [dict(id=str(j), source=str(j), parent=str(j), scale='s', form='target' if j%2 else 'reference')
                 for j in range(16)]
        outcomes = {(str(i), str(j)):int(v) for i, row in enumerate(y) for j, v in enumerate(row)}
        limits = dict(rasch=dict(max_q3=1., root=16., max_infit_error=5., ability_kurtosis_error=5.))
        settings = dict(model='rasch', models=600, items=16, anchors=['0', '2', '4'],
                        prediction_design=dict(minimum_gain=.05, family_sd=.01))
        for complete in (True, False):
            if not complete:
                for i in range(1500, 1800):
                    for j in range(1, 16, 2):
                        outcomes[str(i), str(j)] = 'planned'
            report = analyze(models, items, outcomes, 500, 1, limits)
            checks = evaluate(report, None, dict(complete=False, alerts={}), settings)['checks']
            self.assertEqual(checks['estimable']['status'], '通过')
            check = checks['prediction']
            self.assertEqual(check['status'], '通过' if complete else '证据不足')
            evidence = check['evidence']
            n = 4 if complete else 3
            self.assertEqual(evidence['power'], prediction_power(n, settings))
            self.assertGreater(evidence['power'], .8)
            self.assertEqual(evidence['missing_families'], [] if complete else ['3'])
            delta = evidence['by_family']['all']['delta']
            self.assertEqual(delta['families'], n)
            self.assertEqual(delta['n'], n*300*8)
            self.assertFalse(delta['degenerate'])
            self.assertLess(delta['ci'][1], 0)
            self.assertLess(evidence['by_family']['all']['irt']['ece'], .05)
            self.assertEqual(evidence['coverage']['3'], dict(registered=300, eligible=300 if complete else 0,
                             reference_n=2400, target_n=2400 if complete else 0, predicted_n=2400 if complete else 0,
                             reasons=[] if complete else ['no_target']))
            if not complete:
                self.assertIsNone(evidence['by_family']['3'])
        with self.assertRaisesRegex(ValueError, 'independent model roster'):
            matrix([*models[:-1], dict(models[-1], family='all')], items, outcomes)

    def test_degenerate_prediction(self):
        from Services.Benchmark.v3.calibration import prediction_coverage
        from Services.Benchmark.v3.evidence import prediction_criterion
        from Services.Benchmark.v3.statistics import prediction
        labels = np.array(['a', 'b', 'c'])
        actual = np.array([[1, 0], [0, 1], [1, 0]])
        settings = dict(prediction_design=dict(minimum_gain=.05, family_sd=.01))
        counts = np.full(3, 2)
        coverage = prediction_coverage(labels, counts, counts, counts > 0)
        for sources, reason in ((['x','x'], 'single_source'), (['x','y'], 'constant_difference')):
            prob = np.where(actual, .99, .01)
            baseline = np.full(actual.shape, .5)
            if reason == 'single_source':
                baseline[:, 0] = .6
            masks = {name:labels == name for name in labels}
            masks['all'] = counts > 0
            results = {name:prediction(actual[m], prob[m], baseline[m], labels[m], sources, 500, 1)
                       for name, m in masks.items()}
            delta = results['all']['delta']
            self.assertTrue(delta['degenerate'])
            self.assertIn(reason, delta['reasons'])
            self.assertLess(delta['mean'], 0)
            fit = dict(prediction_coverage=coverage, prediction=results)
            self.assertEqual(prediction_criterion(True, fit, 3, settings)['status'], '证据不足')
        self.assertIsNone(crossed([0, 0], ['a', 'b'], ['x', 'y'], 50, 1)['ci'])
        self.assertEqual(crossed([0]*4, list('aabb'), list('xyxy'), 50, 1)['ci'], [0., 0.])

    def test_matching_excludes_tested_item(self):
        from Services.Benchmark.v3.irt import fit
        from Services.Benchmark.v3.statistics import dif
        for model in ("rasch", "2pl"):
            y, _, _, _ = generate(15, 150, 10, model, "normal")
            est = fit(y, model)
            y[0,1:] = np.nan
            y[1::3,2::3] = np.nan
            matched = leave_one_out(est, y)
            self.assertTrue(np.isnan(matched[0,0]))
            for j in range(y.shape[1]):
                masked = y.copy()
                masked[:, j] = np.nan
                np.testing.assert_allclose(matched[:, j], est.ability(masked)[0], atol=1e-10)
                masked[:, j] = 1-y[:, j]
                np.testing.assert_allclose(matched[:, j], leave_one_out(est, masked)[:, j], atol=1e-10)
        ability = np.tile(np.linspace(-2,2,500),2)
        labels = np.repeat([0,1],500)
        rng = np.random.default_rng(92)
        response = rng.binomial(1, 1/(1+np.exp(-ability*(.1+labels*2))))
        with self.assertRaisesRegex(ValueError, "matching ability column"):
            dif(response[:,None], ability, {"family":labels}, ["item"])
        result = dif(response[:,None], ability[:,None], {"family":labels}, ["item"])[0]
        self.assertTrue(result['material'])
        self.assertGreater(result['interaction'], 1.)

    def test_dif_registered_family_correction(self):
        from Services.Benchmark.v3.evidence import verified_dif_correction
        from Services.Benchmark.v3.statistics import dif, dif_bh
        self.assertEqual(dif_bh([.02, .9, None]), [.06, 1., None])
        self.assertEqual(dif_bh([None, None]), [None, None])
        labels = np.repeat([0, 1], 200)
        theta = np.tile(np.repeat([-1., 1.], 100), 2)
        index = np.arange(len(labels)) % 100
        y = np.column_stack((index < 44+12*labels, index < 50, index < 100)).astype(float)
        tests = dif(y, np.broadcast_to(theta[:, None], y.shape), {'family': labels}, ['a', 'b', 'c'])
        self.assertTrue(verified_dif_correction(tests))
        self.assertAlmostEqual(tests[0]['q'], 3*tests[0]['p'])
        self.assertAlmostEqual(tests[1]['q'], 1.)
        self.assertIsNone(tests[2]['p'])
        self.assertIsNone(tests[2]['q'])
        self.assertIsNone(tests[2]['material'])
        self.assertFalse(verified_dif_correction([dict(tests[0], q=2*tests[0]['p']), *tests[1:]]))

    def test_dif_power(self):
        from Services.Benchmark.v3.dif_power import effect, run, summarize
        grid = np.arange(-2, 2.01, .25)
        for scenario in ('uniform','interaction'):
            offset, interaction = effect(scenario)
            shift = offset+interaction*grid
            a = 1/(1+np.exp(-grid-shift))
            b = 1/(1+np.exp(-grid+shift))
            self.assertAlmostEqual(float(abs(a-b).max()), .10)
        design = dict(per_group=50, items=6, comparisons=12, runs=2, seed=30000, missing=False, model='rasch')
        result = run(design, 2)
        self.assertEqual(len(result['trials']), 6)
        self.assertEqual(result['summary']['interaction']['detected']['n'], 2)
        with self.assertRaisesRegex(ValueError, 'incomplete DIF'):
            summarize(design, result['trials'][:-1])

    def test_block_dif_power(self):
        from Services.Benchmark.v3.dif_power import run_blocks, summarize
        mask = np.ones((24,6),dtype=bool)
        mask[np.arange(24),3+np.arange(24)%3] = False
        roster = [dict(family=str(j//12),format='one',adapter='same') for j in range(24)]
        design = dict(items=6, comparisons=6, runs=2, seed=30000, model='rasch')
        report = run_blocks(design,1,mask,roster)
        registered = report['design']
        self.assertEqual(registered['per_group'],8)
        self.assertEqual(registered['pairs'][0]['item_index'],3)
        self.assertEqual(report['summary']['pairs'][0]['uniform']['detected']['n'],2)
        report['trials'][0]['pair'] = 1
        with self.assertRaisesRegex(ValueError,'DIF pair'):
            summarize(registered,report['trials'])
        with self.assertRaisesRegex(ValueError,'comparison count'):
            run_blocks(dict(design,comparisons=5),1,mask,roster)

    def test_early_dif_trials_keep_full_family(self):
        from Services.Benchmark.v3.dif_power import run_blocks, summarize
        mask = np.ones((10, 32), dtype=bool)
        roster = [dict(family=str(i//5), format='json', adapter='own') for i in range(10)]
        design = dict(items=32, comparisons=32, runs=1, seed=30000, model='rasch')
        report = run_blocks(design, 1, mask, roster)
        trials = report['trials']
        self.assertEqual(summarize(report['design'], trials), report['summary'])
        index = next(i for i, row in enumerate(trials) if not row['tested'])
        self.assertEqual(trials[index]['pvalues'], [None]*32)
        self.assertIsNone(trials[index]['q'])
        trials[index]['pvalues'].pop()
        with self.assertRaisesRegex(ValueError, 'p-values'):
            summarize(report['design'], trials)

    def test_joint_dif_roster_and_overlap(self):
        from Services.Benchmark.v3.blocks import joint_design
        from Services.Benchmark.v3.dif_power import joint_outcome, run_blocks, summarize
        n, p = 360, 6
        roster = [dict(lineage=str(j), family=str(j//180), format=str(j%2), adapter=str(1-j//180),
                       role='calibration', kind='learned') for j in range(n)]
        ids = [str(i) for i in range(p)]
        mask = np.ones((n,p), dtype=bool)
        design = dict(items=p, comparisons=3*p, runs=1, seed=30000, model='rasch')
        result = run_blocks(design, 1, mask, roster, ids)
        spec = result['design']
        self.assertFalse(spec['missing'])
        self.assertEqual([v['alternatives'] for v in spec['pairs']], [[0,2], [1], [0,2]])
        self.assertEqual(spec['protocol'], 'joint-bh-v3')
        self.assertEqual(spec['probability_difference'], .10)
        self.assertEqual(spec['mean_gaps'], [0., .5])
        self.assertEqual(len(result['trials']), 18)
        self.assertEqual([(r['pair'], r['mean_gap']) for r in result['summary']['pairs']],
                         [(i, gap) for i in range(3) for gap in (0., .5)])
        trials = result['trials']
        self.assertTrue(all(len(v['pvalues']) == 3*p for v in trials))
        index = next(i for i, v in enumerate(trials) if v['tested'] == 3*p)
        complete = trials[index]
        altered = dict(tested=complete['tested']-1, hits=[] if complete['hits'] else [0],
                       q=1. if complete['q'] == 0 else 0., rejected=complete['rejected']+1,
                       false_discoveries=complete['false_discoveries']+1)
        for key, value in altered.items():
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'joint DIF'):
                summarize(spec, [*trials[:index], dict(complete, **{key:value}), *trials[index+1:]])
        for value in (None, True, -1., 1.1, float('nan')):
            changed = dict(complete, pvalues=[value, *complete['pvalues'][1:]])
            with self.subTest(p=value), self.assertRaisesRegex(ValueError, 'DIF'):
                summarize(spec, [*trials[:index], changed, *trials[index+1:]])
        old = run_blocks(dict(design, protocol='joint-bh-v1'), 1, mask, roster, ids)
        previous = run_blocks(dict(design, protocol='joint-bh-v2'), 1, mask, roster, ids)
        self.assertEqual(len(old['trials']), 9)
        self.assertEqual(len(previous['trials']), 18)
        for historical in (old, previous):
            self.assertEqual(summarize(historical['design'], historical['trials']), historical['summary'])
            self.assertTrue(all('pvalues' not in row for row in historical['trials']))
        self.assertEqual([{k:v for k,v in r.items() if k != 'mean_gap'} for r in previous['trials']
                          if not r['mean_gap']], old['trials'])
        self.assertEqual({k:v for k,v in complete.items() if k != 'pvalues'}, previous['trials'][index])
        with self.assertRaisesRegex(ValueError, 'p-values'):
            summarize(spec, previous['trials'])
        with self.assertRaisesRegex(ValueError, 'stress design'):
            summarize(dict(spec, mean_gaps=[0.]), result['trials'])
        with self.assertRaisesRegex(ValueError, 'stress design'):
            summarize(dict(spec, probability_difference=.15), result['trials'])
        with self.assertRaisesRegex(ValueError, 'mean gap'):
            summarize(spec, [dict(result['trials'][0], mean_gap=.5), *result['trials'][1:]])
        with self.assertRaisesRegex(ValueError, 'incomplete DIF blocks'):
            summarize(spec, [r for r in result['trials'] if not r['mean_gap']])
        for row in result['summary']['pairs']:
            self.assertEqual(row['null']['fdr'], row['null']['any_false_positive']['estimate'])
        y, *_ = generate(42, n, p, 'rasch', 'normal')
        items = [dict(id=k, source=k, parent=k, scale='s', form='reference' if i < 3 else 'target')
                 for i,k in enumerate(ids)]
        outcomes = {(str(i),str(j)):int(v) for i,r in enumerate(y) for j,v in enumerate(r)}
        from Services.Benchmark.v3.evidence import aligned_dif_tests
        observed = analyze(roster, items, outcomes, 50, 1)
        actual = observed['dif_design']
        tests = observed['fits']['rasch']['dif']
        self.assertTrue(aligned_dif_tests(tests, actual['pairs'], ids))
        self.assertFalse(aligned_dif_tests(tests, actual['pairs'], ids[::-1]))
        self.assertFalse(aligned_dif_tests(tests[:p]+tests[:p]+tests[2*p:], actual['pairs'], ids))
        for names in (['0','0'], ['0',''], ['0'], ['1','0']):
            pairs = [dict(actual['pairs'][0], comparison=names), *actual['pairs'][1:]]
            altered = [dict(t, comparison=names) for t in tests[:p]] + tests[p:]
            self.assertFalse(aligned_dif_tests(altered, pairs, ids))
        self.assertEqual(actual, {k:spec[k] for k in actual})
        from copy import deepcopy
        from Services.Benchmark.benchmark import digest
        from Services.Benchmark.v3.evidence import evaluate
        for report in (old, previous, result):
            settings = dict(model='rasch', models=n, items=p, dif_power_digest=digest(report))
            check = evaluate(observed, None, dict(complete=False, alerts={}), settings, report)['checks']['dif']
            self.assertEqual(check['status'], '证据不足')
        forged = deepcopy(result)
        forged['summary']['pairs'][0]['uniform']['fdr'] += .01
        with self.assertRaisesRegex(ValueError, 'summary differs'):
            evaluate(observed, None, dict(complete=False, alerts={}), dict(settings, dif_power_digest=digest(forged)), forged)
        self.assertNotEqual(actual, joint_design(mask, roster[::-1], ids))
        self.assertNotEqual(actual, joint_design(mask, roster, ids[::-1]))
        hits = [0, 6, 12, 13]
        row = dict(pair=0, tested=18, hits=hits, q=0., difference=.099, scenario='uniform',
                   pvalues=[0. if k in hits else 1. for k in range(18)])
        outcome = joint_outcome(spec, row)
        self.assertTrue(outcome['detected'])
        self.assertFalse(outcome['material'])
        self.assertEqual(outcome['false_discoveries'], 2)
        self.assertEqual(joint_outcome(spec, dict(row, scenario='null'))['false_discoveries'], 4)
        result['trials'][0]['false_discoveries'] += 1
        with self.assertRaisesRegex(ValueError, 'inconsistent joint DIF'):
            summarize(spec, result['trials'])
        mask[np.arange(n),3+np.arange(n)%3] = False
        blocked = run_blocks(design, 1, mask, roster, ids)
        self.assertTrue(blocked['design']['missing'])
        self.assertEqual(blocked['design']['pairs'][0]['item_index'], 3)
        self.assertEqual(blocked['design']['pairs'][0]['alternatives'], [0,2])

    def test_dif_power_and_fdr_boundaries(self):
        from Services.Benchmark.v3.dif_power import joint_outcome, scenario_rates
        from Services.Benchmark.v3.evidence import dif_criterion, dif_metrics
        from Services.Benchmark.v3.statistics import dif
        design = dict(items=3, pairs=[dict(item_index=0, alternatives=[0])], comparisons=3, seed=0, runs=20)
        trials = []
        for scenario in ('null', 'uniform', 'interaction'):
            for seed in range(20):
                detected = scenario != 'null' and seed < 16
                hits = ([0] if detected else []) + ([2] if seed == 19 else [])
                row = dict(pair=0, tested=3, seed=seed, scenario=scenario, hits=hits,
                           q=.05 if detected else .051, difference=.099)
                trials.append(dict(row, **joint_outcome(design, row)))
        metrics = dif_metrics(scenario_rates(design, trials))
        self.assertEqual(metrics['rates'], dict(detected=.8, material=0.))
        self.assertEqual(metrics['power'], .8)
        self.assertEqual(metrics['alternative_fdr'], .05)
        self.assertEqual(metrics['null_fdr'], .05)
        labels = np.repeat([0,1], 200)
        groups = {dimension:labels for dimension in ('family','format','adapter')}
        theta = np.tile(np.linspace(-2, 2, 200), 2)
        response = np.tile(np.random.default_rng(315).binomial(1, .5, 200), 2)
        tests = dif(response[:, None], theta[:, None], groups, ['item'])
        self.assertEqual(dif_criterion(True, tests, metrics.copy())['status'], '通过')
        for change in (dict(q=.01), dict(material=True), dict(p=None), dict(p=True)):
            altered = [dict(tests[0], **change), *tests[1:]]
            self.assertEqual(dif_criterion(True, altered, metrics.copy())['status'], '证据不足')
        for field in ('null_fdr', 'alternative_fdr'):
            self.assertEqual(dif_criterion(True, tests, {**metrics, field:.051})['status'], '未通过')
        self.assertEqual(dif_criterion(True, tests, dict(metrics, power=.799))['status'], '未通过')
        shifted = dif(response[:, None], (theta+.6*labels)[:, None], groups, ['item'])
        self.assertAlmostEqual(shifted[0]['ability_gap'], .6)
        self.assertEqual(dif_criterion(True, shifted, metrics.copy())['status'], '证据不足')

    def test_statistics(self):
        from Services.Benchmark.v3.evidence import prediction_power
        design = dict(prediction_design=dict(minimum_gain=.05, family_sd=.01))
        self.assertIsNone(prediction_power(2, design))
        self.assertIsNone(prediction_power(7, {}))
        self.assertGreater(prediction_power(7, design), .8)
        self.assertFalse(connected([[0, np.nan], [np.nan, 1]]))
        self.assertTrue(connected([[0, 0], [np.nan, 1]]))
        np.testing.assert_allclose(adjust([.5, .01, .03], 'holm'), [.5, .03, .06])
        self.assertEqual(icc([[1, 1], [2, 2], [3, 3]]), 1.)
        self.assertEqual(link([0, 1, 2], [1, 2, 3], ['a', 'b', 'c'], 'rasch')['stable_fraction'], 1.)
        estimate = crossed([0, 1, 0, 1], ['a','a','b','b'], [0,1,0,1], 5000, 73)
        self.assertEqual(estimate['ci'], [0., 1.])
        self.assertGreater(power(5000, 5000, 1, 100, 13, .3)['paired'], .8)
