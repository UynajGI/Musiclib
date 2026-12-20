import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.v3.design import pool
from Services.Benchmark.v3.reproduce import differences


class DesignTest(unittest.TestCase):
    def test_frozen_incomplete_blocks(self):
        from Services.Benchmark.v3.bank import score_response, synthetic
        from Services.Benchmark.v3.calibration import analyze
        from Services.Benchmark.v3.evidence import quota_report
        from Services.Benchmark.v3.pilot import save
        from Services.Benchmark.v3.private import assignments, prepare
        sources = synthetic(20,315)
        tasks, _ = prepare(sources)
        records = [r for r in sources if r['split'] in ('reference','target')]
        anchors = [r['id'] for r in records if r['split']=='reference']
        targets = [r['id'] for r in records if r['split']=='target']
        models = [dict(lineage=f'm{j}', family='cal' if j<4 else 'held', kind='learned',
                       role='calibration' if j<4 else 'validation', weights=f'w{j}', configuration='test',
                       adapter='builtin', format='ScoreData', exposure='verified', pretraining='none',
                       license='project-generated', track='raw', assigned=anchors+[k for k in targets if j==4 or k!=targets[j]])
                  for j in range(5)]
        items = assignments(sources,models)
        outcomes = {}
        for j, model in enumerate(models):
            for record in records:
                key = record['id']
                score = record['score'] if j%2 else None
                outcomes[model['lineage'],key] = (score_response(tasks[key],score)['success']
                                                  if key in model['assigned'] else 'planned')
        report = analyze(models,items,outcomes,100,37)
        self.assertTrue(report['connected'])
        self.assertTrue(report['allocation']['balanced'])
        self.assertEqual(report['allocation']['pair_frequency'],2)
        self.assertEqual(report['status'],'insufficient')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            save(root/'sources',sources)
            save(root/'models',models)
            command = [sys.executable,'-m','Services.Benchmark.v3.simulate','--model','rasch','--scenario','missing',
                       '--models','4','--items','8','--runs','2']
            path = root/'simulation'
            subprocess.run([*command,str(path),'--blocks',str(root/'sources'),str(root/'models')],check=True,capture_output=True)
            design = pool([path])[0]
            self.assertEqual(design['blocks'],report['allocation'])
            control = root/'control'
            subprocess.run([*command,str(control),'--seed','10000'],check=True,capture_output=True)
            with self.assertRaisesRegex(ValueError,'mixed simulation assignment designs'):
                pool([path],[control])
        settings = dict(models=4,items=8,anchors=anchors,null_scenario='missing')
        quota = quota_report(report,design,settings)
        self.assertTrue(quota['ready'])
        self.assertEqual((quota['lineages'],quota['minimum_assigned'],quota['minimum_observed']),(4,3,3))
        self.assertFalse(quota_report(report,{},settings)['ready'])
        self.assertFalse(quota_report(report,{},dict(settings,null_scenario='normal'))['ready'])
        self.assertFalse(quota_report(report,design,dict(settings,models=5))['ready'])
        failed = outcomes.copy()
        failed['m4',anchors[0]] = 'infrastructure'
        incomplete = analyze(models,items,failed,100,37)
        row = next(r for r in incomplete['items'] if r['item']==anchors[0])
        self.assertEqual(row['validation']['infrastructure'],1)
        self.assertEqual(row['infrastructure'],0)
        self.assertFalse(quota_report(incomplete,design,settings)['ready'])
        failed['m0',targets[0]] = 1
        with self.assertRaisesRegex(ValueError,'frozen assignments'):
            analyze(models,items,failed,100,37)

    def test_pooled_trials(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/'runs.json'
            subprocess.run([sys.executable, '-m', 'Services.Benchmark.v3.simulate', str(path), '--model','rasch',
                            '--runs','2','--models','30','--items','10','--workers','2'], check=True, capture_output=True)
            from Services.Benchmark.v3.evidence import evaluate
            from Services.Benchmark.v3.pilot import pilot_calibration, replay, start
            from Services.Benchmark.v3.bank import synthetic
            design = pool([path])[0]
            from Services.Benchmark.v3.simulation_audit import audit
            with self.assertRaisesRegex(ValueError, "seeds overlap"):
                audit([path],[path],3)
            for seed in (5000, 10000):
                control = Path(temp)/f"control-{seed}.json"
                subprocess.run([sys.executable, "-m", "Services.Benchmark.v3.simulate", str(control), "--model","rasch",
                                "--runs","2","--models","30","--items","10","--seed",str(seed)], check=True, capture_output=True)
                if seed == 5000:
                    with self.assertRaisesRegex(ValueError, "exploratory normal seeds"):
                        audit([path],[control],3)
                    with self.assertRaisesRegex(ValueError, "exploratory normal seeds"):
                        pool([path,control])
            missing = []
            for seed in (11, 20000):
                target = Path(temp)/f'missing-{seed}.json'
                subprocess.run([sys.executable, '-m', 'Services.Benchmark.v3.simulate', str(target), '--model','rasch',
                                '--runs','2','--models','30','--items','10','--scenario','missing','--seed',str(seed)],
                               check=True, capture_output=True)
                missing.append(target)
            with self.assertRaisesRegex(ValueError, 'missing threshold and independent control seeds overlap'):
                audit(missing[:1],missing[:1],3)
            with self.assertRaisesRegex(ValueError, 'missing threshold and independent control seeds overlap'):
                pool(missing[:1],missing[:1])
            with self.assertRaisesRegex(ValueError, 'normal threshold and independent control seeds overlap'):
                pool([path],[path])
            with self.assertRaisesRegex(ValueError, 'without matching design'):
                pool([path],missing[1:])
            pooled = pool([path,missing[0]],[control,missing[1]])
            self.assertEqual(pooled,pool([missing[0],path],[missing[1],control]))
            self.assertEqual(pooled[0]['scenarios']['missing']['control_runs'],2)
            self.assertNotEqual(pooled[0]['scenarios']['normal']['control_digest'],
                                design['scenarios']['normal']['control_digest'])
            summary = audit([path,missing[0]],[control,missing[1]],3)
            null = summary['designs'][0]['scenarios']['missing']
            self.assertEqual(null['independent_false_positive']['total'], 2)
            self.assertNotIn('identification', null)
            self.assertEqual(null['threshold_runs'], 2)
            self.assertFalse(summary["supplied_groups_complete_500"])
            self.assertEqual(summary["quantiles"]["joint"], .975)
            self.assertEqual(summary["quantiles"]["joint_infit"], 1-.05/3)
            thresholds = summary["designs"][0]["thresholds"]
            self.assertEqual(set(thresholds["joint"]), {"max_q3", "root"})
            self.assertEqual(set(thresholds["joint_infit"]), {"max_q3", "root", "max_infit_error"})
            rates = summary["designs"][0]["independent_false_positive"]
            self.assertEqual(rates["total"], 2)
            self.assertEqual(rates["joint"]["n"], 2)
            self.assertEqual(rates["joint_infit"]["n"], 2)
            self.assertEqual(summary["designs"][0]["deficit"], 27)
            self.assertFalse(design['complete'])
            root = Path(temp)/'pilot'
            binding = start(root, synthetic(10, 126), 126)
            bank, _, runs, _ = replay(root, binding)
            evidence = evaluate(pilot_calibration(bank, runs), None, design, design)
            self.assertFalse(evidence['statistical_criteria'])
            self.assertEqual(len(evidence['outstanding']), 6)
            with self.assertRaisesRegex(ValueError, 'duplicate'):
                pool([path, path])

    def test_tolerance_excludes_discrete_fields(self):
        self.assertEqual(list(differences([1., 1], [1.00005, 0], 1e-4, 'x')), ['x/1'])
        self.assertEqual(list(differences([1., 1], [1.00005, 1], 1e-6, 'x')), ['x/0'])
