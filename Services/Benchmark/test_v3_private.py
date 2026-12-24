import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.benchmark import digest
from Services.Benchmark.v3.bank import synthetic
from Services.Benchmark.v3.learners import train
from Services.Benchmark.v3.pilot import invoke, read, save
from Services.Benchmark.v3.private import audit, freeze, load, requests


class PrivateTest(unittest.TestCase):
    def test_event_format_does_not_interrupt_batch(self):
        from copy import deepcopy
        from Services.Benchmark.v3.bank import item, score_response
        from Services.Benchmark.v3.private import check, prepare
        records = synthetic(10,56)
        source = records[0]
        task = item(source)
        damaged = deepcopy(source['score'])
        del damaged['voices'][0][0]['id']
        direct = score_response(task, damaged)
        self.assertEqual(direct['success'], 0)
        self.assertEqual(direct['status'], 'parse_error')
        self.assertEqual(direct['diagnostics'][0]['path'], 'voices[0][0].id')
        self.assertNotIn('id', damaged['voices'][0][0])
        tasks, _ = prepare(records)
        assigned = [r for r in records if r['split'] in ('reference','target')]
        weights = train('markov', [r for r in records if r['split']=='train'])
        model = dict(lineage='markov', family='markov', weights=digest(weights), assigned=[r['id'] for r in assigned])
        batch = requests(model,tasks)
        raw = invoke(weights,batch)
        rows = [dict(**a,request=digest(q),status='returned',tokens=0,cost=0) for q,a in zip(batch,raw,strict=True)]
        initial = check(model,tasks,dict(model=digest(model),responses=rows))
        first = assigned[0]['id']
        for mode in ('missing','duplicate','blank','null','numeric','list','control','foreign','no_pitch','non_event'):
            with self.subTest(mode=mode):
                responses = deepcopy(rows)
                score = responses[0]['score']
                voice = score['voices'][0]
                expected = 'voices[0][0].id'
                if mode=='missing':
                    del voice[0]['id']
                elif mode=='duplicate':
                    voice[1]['id'] = voice[0]['id']
                    expected = 'voices[0][1].id'
                elif mode=='no_pitch':
                    del voice[0]['pitch']
                    expected = 'voices[0][0].pitch'
                elif mode=='non_event':
                    voice[0] = None
                    expected = 'voices[0][0]'
                else:
                    voice[0]['id'] = dict(blank='  ',null=None,numeric=3,list=[],control='a\nb',foreign='foreign-id')[mode]
                direct = score_response(tasks[first],score)
                self.assertEqual(direct['success'],0)
                self.assertEqual(direct['status'],'parse_error')
                self.assertEqual(direct['diagnostics'][0]['path'],expected)
                self.assertEqual(direct['diagnostics'][0]['locations'],[])
                checked = check(model,tasks,dict(model=digest(model),responses=responses))
                self.assertEqual(checked,{**initial,first:direct})

    def test_process_isolation(self):
        from Services.Benchmark.v3.acceptance import isolation
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)/"processes.json"
            process = subprocess.run([sys.executable, "-m", "Services.Benchmark.v3.isolation", str(output)],
                                     capture_output=True, timeout=300)
            self.assertEqual(process.returncode, 0, process.stderr)
            report = read(output)
            self.assertTrue(report["process_checks_passed"])
            self.assertEqual({r["kind"]: r["accepted"] for r in report["attempts"]},
                             {"concurrent": 1, "replacement": 0, "feedback": 0})
            sources = synthetic(20, 315)
            weights = train("markov", [s for s in sources if s["split"] == "train"])
            model = dict(lineage="markov", family="markov", kind="learned", role="calibration", weights=digest(weights),
                         configuration="greedy", adapter="builtin", format="ScoreData", exposure="verified",
                         pretraining="none", license="project-generated", track="raw",
                         assigned=[s["id"] for s in sources if s["split"] in ("reference", "target")])
            bank = Path(temp)/"bank"
            self.assertEqual(freeze(bank, sources, [model]), report["binding"])
            manifest, _ = load(bank, report["binding"])
            self.assertEqual(isolation(manifest, report)["status"], "证据不足")
            attempt = report['attempts'][0]
            attempt['lineage'] = 'markov'
            receipt = next(r['receipt'] for r in attempt['records'] if r['accepted'])
            accounts = dict(training='train', calibration='fit', submission='submit', audit='inspect')
            process_logs = dict(report, scope='private', accounts=accounts)
            def assess(logs):
                return isolation(manifest, logs, {'markov':receipt})
            self.assertEqual(assess(process_logs)['status'], '通过')
            for name in ('TRAIN', 'ｆｉＴ', 'Submit'):
                changed = dict(process_logs, accounts=dict(accounts, audit=name))
                self.assertIn('shared accounts', assess(changed)['failures'])
            for name in (' audit', 'audit ', 'audit\u200b', '', None, 1):
                changed = dict(process_logs, accounts=dict(accounts, audit=name))
                self.assertIn('invalid custodian account', assess(changed)['failures'])
            for experiment in report['attempts']:
                kind = experiment['kind']
                worker = experiment['records'][0]['pid']
                records = [dict(r, pid=worker) for r in experiment['records']]
                changed = dict(experiment, records=records, log_sha256=digest(records))
                attempts = [changed if e['kind'] == kind else e for e in report['attempts']]
                self.assertIn('process roster:'+kind, assess(dict(process_logs, attempts=attempts))['failures'])
            self.assertIn('concurrent ledger mismatch', isolation(manifest, dict(report,scope='private'),
                          {'markov':digest(receipt)})['failures'])
            rejected = next(r for r in attempt['records'] if not r['accepted'])
            rejected['reason'] = 'other failure'
            attempt['log_sha256'] = digest(attempt['records'])
            self.assertIn('unexpected rejection:concurrent', isolation(manifest,report)['failures'])
            report["attempts"][0]["records"][0]["accepted"] = None
            self.assertEqual(isolation(manifest, report)["status"], "未通过")

    def test_retrain_update(self):
        from Services.Benchmark.v3.acceptance import diagnosis
        from Services.Benchmark.v3.updates import run
        records = synthetic(20, 315)
        inputs = [r for r in records if r['split'] in ('train','dev')]
        with self.assertRaisesRegex(ValueError, 'development melody'):
            run(records, 'markov', None)
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp)/'train-dev.json'
            target_path = Path(temp)/'target.json'
            output = Path(temp)/'updated.json'
            save(source, inputs)
            save(target_path, [r for r in records if r['split']=='target'])
            command = [sys.executable, '-m', 'Services.Benchmark.v3.updates', str(source), str(output),
                       '--family', 'markov']
            binding = subprocess.check_output(command, text=True, timeout=120).strip()
            replayed = subprocess.check_output([*command, '--replay', binding], text=True, timeout=120).strip()
            self.assertEqual(binding, replayed)
            development = read(output)
            result = diagnosis([], None, [], [development], records)
            self.assertIn('independent target retest:markov', result['missing'])
            confirmation = Path(temp)/'confirmation.json'
            command = [sys.executable, '-m', 'Services.Benchmark.v3.updates', str(source), str(confirmation),
                       '--family', 'markov', '--target', str(target_path), '--development', str(output)]
            binding = subprocess.check_output(command, text=True, timeout=120).strip()
            self.assertEqual(subprocess.check_output([*command, '--replay', binding], text=True, timeout=120).strip(), binding)
            archive = read(confirmation)
            result = diagnosis([], None, [], [archive], records)
            metrics = result['metrics']['updates']['markov']
            self.assertEqual(metrics['independent']['before']['n'], 4)
            self.assertFalse(metrics['independent_material'])
            self.assertNotIn('independent new target material:markov', result['missing'])
            self.assertNotIn('independent target retest:markov', result['missing'])
            self.assertEqual('verified target update and independent retest' in result['missing'],
                             metrics['before_weights'] == metrics['after_weights'])
            self.assertEqual(metrics['selected_weights'], digest(development[development['metrics']['selected']]))
            from copy import deepcopy
            broken = dict(archive, target='changed')
            self.assertIn('frozen target roster:markov', diagnosis([], None, [], [broken], records)['failures'])
            short = deepcopy(archive)
            short['phases']['target_after'].pop()
            self.assertIn('independent target retest:markov', diagnosis([], None, [], [short], records)['missing'])
            for field in ('success', 'weights'):
                broken = deepcopy(archive)
                row = broken['phases']['target_after'][0]
                row[field] = 1-row[field] if field == 'success' else 'changed'
                with self.assertRaises(ValueError):
                    diagnosis([], None, [], [broken], records)
            broken = dict(archive, selected_weights='changed')
            with self.assertRaisesRegex(ValueError, 'target update confirmation mismatch'):
                diagnosis([], None, [], [broken], records)
            development['metrics']['selected'] = 'changed'
            with self.assertRaisesRegex(ValueError, 'training update mismatch'):
                diagnosis([], None, [], [development], records)

    def test_registered_new_target_update(self):
        from copy import deepcopy
        from Services.Benchmark.v3.acceptance import diagnosis
        from Services.Benchmark.v3.updates import confirmation_registration, run
        sources = synthetic(40, 315)
        records = sources[:20]
        fresh = [r for r in sources[20:] if r['split']=='target']
        inputs = [r for r in records if r['split'] in ('train','dev')]
        development = run(inputs, 'markov', None)
        registration = confirmation_registration(records, fresh, development)
        settings = dict(update_confirmations=[registration])
        from Services.Benchmark.v3.updates import confirm
        ordinary = confirm(inputs, [r for r in records if r['split'] == 'target'], development, None)
        replacement = diagnosis([], None, [], [ordinary], records, settings)
        self.assertIn('independent update registration mismatch:markov', replacement['failures'])
        self.assertIn('verified target update and independent retest', replacement['missing'])
        with tempfile.TemporaryDirectory() as temp:
            bank, target, source, update, output = [Path(temp)/p for p in
                ('bank.json', 'target.json', 'train-dev.json', 'update.json', 'independent.json')]
            save(bank, records)
            save(target, fresh)
            save(source, inputs)
            save(update, development)
            command = [sys.executable, '-m', 'Services.Benchmark.v3.updates', str(source), str(output),
                       '--family', 'markov', '--target', str(target), '--development', str(update), '--bank', str(bank)]
            binding = subprocess.check_output(command, text=True, timeout=120).strip()
            self.assertEqual(subprocess.check_output([*command, '--replay', binding], text=True, timeout=120).strip(), binding)
            archive = read(output)
        self.assertEqual(archive['registration'], registration)
        result = diagnosis([], None, [], [archive], records, settings)
        self.assertEqual(result['failures'], [])
        metrics = result['metrics']['updates']['markov']
        self.assertTrue(metrics['independent_material'])
        self.assertEqual(metrics['selected_weights'], digest(development[metrics['selected']]))
        for phase in ('before','after'):
            self.assertEqual(metrics['independent'][phase]['n'], len(fresh))
            short = deepcopy(archive)
            short['confirmation']['phases']['target_'+phase].pop()
            self.assertIn('independent target retest:markov', diagnosis([], None, [], [short], records, settings)['missing'])
        self.assertIn('registered independent target:markov', diagnosis([], None, [], [archive], records)['missing'])
        self.assertIn('independent target retest:markov', diagnosis([], None, [], [], records, settings)['missing'])
        for field in ('bank','development','target','count'):
            altered = dict(update_confirmations=[{**registration, field:'changed'}])
            report = diagnosis([], None, [], [archive], records, altered)
            self.assertIn('independent update registration mismatch:markov', report['failures'])
        with self.assertRaisesRegex(ValueError, 'duplicate source'):
            confirmation_registration(records, [r for r in records if r['split']=='target'], development)
        related = deepcopy(archive)
        related['target_records'][0]['adaptations'] = [records[-1]['work']]
        with self.assertRaisesRegex(ValueError, 'connected component'):
            diagnosis([], None, [], [related], records, settings)
        for phase, field in (('target_before','success'),('target_after','weights')):
            broken = deepcopy(archive)
            row = broken['confirmation']['phases'][phase][0]
            row[field] = 1-row[field] if field=='success' else 'changed'
            with self.assertRaisesRegex(ValueError, 'rescoring mismatch'):
                diagnosis([], None, [], [broken], records, settings)
        for field in ('selected_weights','target'):
            broken = deepcopy(archive)
            broken['confirmation'][field] = 'changed'
            with self.assertRaisesRegex(ValueError, 'target update confirmation mismatch'):
                diagnosis([], None, [], [broken], records, settings)

    def test_stochastic_retest(self):
        from Services.Benchmark.v3.acceptance import observations, reliability
        from Services.Benchmark.v3.private import assignments, submit
        sources = synthetic(20, 315)
        weights = train('markov', [r for r in sources if r['split']=='train'])
        seeds = [list(range(5)), list(range(5,10))]
        model = dict(lineage='markov', family='markov', kind='learned', role='calibration', weights=digest(weights),
                     configuration='sampling', adapter='builtin', format='ScoreData', exposure='verified',
                     pretraining='none', license='project-generated', track='raw', deterministic=False,
                     retest_seeds=seeds, assigned=[r['id'] for r in sources if r['split'] in ('reference','target')])
        with self.assertRaisesRegex(ValueError, 'retest seeds'):
            assignments(sources, [dict(model, retest_seeds=[seeds[0],seeds[0]])])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'private'
            binding = freeze(root, sources, [model])
            manifest, tasks = load(root, binding)
            batch = requests(model, tasks)
            rounds = []
            for group in seeds:
                draws = []
                for seed in group:
                    answers = invoke(weights, [dict(q, sample_seed=seed*len(batch)+i) for i,q in enumerate(batch)])
                    responses = [dict(**a, request=digest(q), status='returned', tokens=0, cost=0)
                                 for q,a in zip(batch, answers, strict=True)]
                    draws.append(dict(seed=seed, submission=dict(model=digest(model), responses=responses)))
                rounds.append(draws)
            receipt = submit(root, binding, 'markov', rounds[0][0]['submission'])
            rows, _ = observations(root, manifest, tasks, {'markov':receipt})
            repeat = dict(markov=dict(rounds=rounds))
            report = reliability(rows, repeat, tasks, [model], False)
            self.assertIn('incomplete retest:markov', report['missing'])
            self.assertIsNone(report['metrics']['first_difference'])
            summary = report['metrics']['retests']['markov']
            self.assertEqual(summary['samples_per_round'], 5)
            self.assertEqual(summary['verified_calls'], 0)
            self.assertIsNone(summary['mean_within_task_variance'])
            rounds[0][0]['submission']['responses'][0]['elapsed_ns'] += 1
            with self.assertRaisesRegex(ValueError, 'first sample'):
                reliability(rows, repeat, tasks, [model], False)

    def test_polyphonic_import(self):
        from Services.Composer.composer import build_score
        from Services.Benchmark.audit_reference import fixtures
        from Services.Benchmark.v3.bank import imported_task, score_response
        for rule, plan, harmony, good, bad in fixtures():
            if rule not in ('space', 'resolution'):
                continue
            score = build_score(good)
            source = dict(id=rule, work=rule, split='dev', kind='constrained_generation', license='project-generated',
                          uri='urn:musiclib:'+rule, score=score, sha256=digest(score),
                          specification=dict(plan=plan.data, rules=[rule], harmony=harmony, tradition='western_tonal'))
            task = imported_task(source)
            self.assertEqual(score_response(task, score)['success'], 1)
            failure = score_response(task, build_score(bad))
            self.assertEqual(failure['success'], 0)
            self.assertIn(rule, [r['rule'] for r in failure['diagnostics']])

    def test_prepare_preserves_development_for_polyphonic_tasks(self):
        from copy import deepcopy
        from Services.Composer.composer import build_score
        from Services.Composer.generator_plan import Plan
        from Services.Benchmark.v3.bank import key, score_response
        from Services.Benchmark.v3.private import prepare
        records = synthetic(160, 315)
        controls = []
        for record in records:
            if record['split'] != 'dev':
                continue
            voice = record['score']['voices'][0]
            durations = [e['duration'] for e in voice]
            width = sum(d[0] for d in durations[:4])
            names = ('lead', 'middle', 'bass')
            plan = Plan(key='C major', meter=(width,4), sections=[('A',2)],
                        parts={name:(40,100) for name in names}).harmony(['I'])
            for name in names:
                plan = plan.rhythm(name, [[d[0] for d in durations[:4]], [d[0] for d in durations[4:]]])
            record['score'] = build_score([[dict(pitch=key(e)+shift, duration=e['duration']) for e in voice]
                                           for shift in (0,4,7)])
            record['sha256'] = digest(record['score'])
            record['kind'] = 'constrained_generation'
            record['specification'] = dict(plan=plan.data, rules=['range'], harmony=['I','I'],
                                           tradition='western_tonal', development=True)
            constant = build_score([[dict(pitch=pitch, duration=d) for d in durations] for pitch in (60,64,67)])
            controls.append((record['id'],constant))
        tasks, profile = prepare(records)
        self.assertEqual(len(controls),32)
        for name, constant in controls:
            self.assertIs(tasks[name]['input']['development'], True)
            verdict = score_response(tasks[name],constant)
            self.assertEqual(verdict['success'],0)
            self.assertIn('development', {d['rule'] for d in verdict['diagnostics']})
        source = next(r for r in records if 'specification' in r)
        damaged = deepcopy(source)
        damaged['specification']['development'] = 'yes'
        from Services.Benchmark.v3.bank import imported_task
        with self.assertRaisesRegex(ValueError, 'development must be a boolean'):
            imported_task(damaged)

    def test_local_certificates_without_external_kernel(self):
        from Services.Benchmark.v3.acceptance import replay_fields, reproduction
        from Services.Benchmark.v3.bank import item, score_response
        from Services.Benchmark.v3.certificates import export_rows
        source = next(r for r in synthetic(10, 315) if r['split'] == 'reference')
        task, score = item(source), source['score']
        tasks = {source['id']: task}
        rows = [dict(id=source['id'], family='witness', lineage='witness', response=dict(score=score),
                     audit=score_response(task, score))]
        fields = replay_fields(digest(tasks), rows, {}, {}, {})
        root = os.environ.get('COMPOSER_LEAN_ROOT')
        with tempfile.TemporaryDirectory() as temp:
            archive = export_rows(tasks, rows, Path(temp)/'certificates', Path(root) if root else None)
        self.assertEqual(len(archive['entries']), 1)
        self.assertEqual(archive['audited'], int(bool(root)))
        local = archive['entries']
        result = reproduction(rows, tasks, {}, fields, local)
        self.assertEqual(result['status'], '证据不足')
        self.assertIn('external kernel audit', result['missing'])
        self.assertEqual(result['failures'], [])
        conflict = reproduction(rows, tasks, dict(kernel={}), fields, local)
        self.assertEqual(conflict['status'], '未通过')
        self.assertIn('kernel replay mismatch', conflict['failures'])
        matched = reproduction(rows, tasks, dict(kernel=local), fields, local)
        self.assertEqual(matched['failures'], [])
        self.assertNotIn('external kernel audit', matched['missing'])

    def test_competing_submissions(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)/'private'
            records = synthetic(20, 315)
            weights = train('markov', [r for r in records if r['split'] == 'train'])
            model = dict(lineage='single', family='markov', kind='learned', role='calibration',
                         weights=digest(weights), configuration='greedy', adapter='builtin', format='ScoreData',
                         exposure='verified', pretraining='none', license='project-generated', track='raw',
                         assigned=[r['id'] for r in records if r['split'] in ('reference','target')])
            other = train('ridge', [r for r in records if r['split'] == 'train'])
            held = dict(model, lineage='held', family='ridge', role='validation', weights=digest(other))
            from Services.Benchmark.v3.design import pool
            simulation = Path(temp)/"simulation.json"
            subprocess.run([sys.executable, "-m", "Services.Benchmark.v3.simulate", str(simulation), "--model", "rasch",
                            "--models", "20", "--items", "8", "--runs", "2"], capture_output=True, check=True)
            settings = dict(model="rasch", models=20, items=8, nodes=61, simulation_digest=digest(pool([simulation])),
                            anchors=[r["id"] for r in records if r["split"]=="reference"][:3])
            binding = freeze(root, records, [model, held], settings)
            manifest, tasks = load(root, binding)
            batch = requests(model, tasks)
            raw = invoke(weights, batch)
            response = dict(model=digest(model), responses=[dict(**row, request=digest(q), status='returned', tokens=0, cost=0)
                                                            for row,q in zip(raw, batch, strict=True)])
            path = Path(temp)/'submission.json'
            save(path, response)
            cmd = [sys.executable, '-m', 'Services.Benchmark.v3.private', 'submit', str(root),
                   '--binding', binding, '--lineage', 'single', '--input', str(path)]
            workers = [subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) for _ in range(2)]
            results = [worker.communicate(timeout=90) for worker in workers]
            self.assertEqual(sum(worker.returncode == 0 for worker in workers), 1, results)
            receipt = next(out.strip() for out, _ in results if out.strip())
            from Services.Benchmark.v3.private import submit
            with self.assertRaises(FileNotFoundError):
                submit(root, binding, 'held', response)
            audit(root, binding, {'single':receipt}, seal=True)
            raw = invoke(other, batch)
            validation = dict(model=digest(held), responses=[dict(**row, request=digest(q), status='returned', tokens=0, cost=0)
                                                              for row,q in zip(raw, batch, strict=True)])
            seal = root/'sealed.json'
            original = read(seal)
            for field in ('parameters','receipts'):
                seal.unlink()
                save(seal, dict(original, **{field:'changed'}))
                with self.assertRaisesRegex(ValueError, 'calibration'):
                    submit(root, binding, 'held', validation)
                self.assertFalse((root/(digest(held)+'.json')).exists())
            seal.unlink()
            save(seal, original)
            other_receipt = submit(root, binding, 'held', validation)
            report = audit(root, binding, {'single':receipt, 'held':other_receipt})
            self.assertEqual(report['status'], 'insufficient')
            receipts = Path(temp)/"receipts.json"
            save(receipts, dict(single=receipt, held=other_receipt))
            output = Path(temp)/"formal.json"
            process = subprocess.run([sys.executable, "-m", "Services.Benchmark.v3.acceptance", str(root), binding,
                                      str(receipts), str(output), "--simulation", str(simulation)], capture_output=True)
            self.assertEqual(process.returncode, 2, process.stderr)
            conclusion = read(output)
            self.assertFalse(conclusion["eligible"])
            self.assertEqual(len(conclusion["dimensions"]), 10)
            from Services.Benchmark.v3.acceptance import observations
            from Services.Benchmark.v3.fairness import fairness
            from Services.Benchmark.v3.private import assignments
            all_rows, _ = observations(root,manifest,tasks,read(receipts))
            subset = dict(held, assigned=held['assigned'][:-2], unsupported=held['assigned'][-1:])
            with self.assertRaisesRegex(ValueError, 'unsupported'):
                assignments(records,[model,dict(subset,unsupported=subset['assigned'][:1])])
            assignments(records,[model,subset])
            rows = [r for r in all_rows if r['lineage']=='single' or r['id'] in subset['assigned']]
            from Services.Benchmark.v3.native_io import encode
            with self.assertRaisesRegex(ValueError, 'format'):
                assignments(records, [model, dict(subset, native_format='midi')])
            logs = [dict(lineage=r['lineage'], id=r['id'], request=r['response']['request'], lost_fields=[],
                         native=encode(r['response']['score'], 'ScoreData'),
                         score_sha256=digest(r['response']['score']),roundtrip=r['response']['score'])
                    for r in rows if r['id'] in subset['assigned']]
            dif = conclusion['irt']['checks']['dif']
            partial = fairness(rows,tasks,[model,subset],settings,dict(raw=logs),dif)
            self.assertEqual(partial['metrics']['n'],14)
            self.assertEqual(partial['metrics']['tracks']['raw']['n'],12)
            self.assertEqual(partial['metrics']['support']['held']['planned'],1)
            self.assertEqual(partial['metrics']['support']['held']['unsupported_fraction'],1/8)
            self.assertFalse(partial['failures'])
            self.assertNotIn('raw adapter logs',partial['missing'])
            self.assertNotIn('common comparison subset',partial['missing'])
            logs[0]['roundtrip'] = None
            changed = fairness(rows,tasks,[model,subset],settings,dict(raw=logs),dif)
            self.assertEqual(changed['status'],'未通过')
            self.assertIn('raw adapter roundtrip',changed['failures'][0])
            assertions = {k:dict(status='通过') for k in conclusion['dimensions']}
            package = dict(schema='musiclib.benchmark.v3.external', binding=binding, receipts=digest(read(receipts)),
                           evidence=dict(eligible=True, dimensions=assertions))
            external = Path(temp)/'claims.json'
            save(external,package)
            rejected = Path(temp)/'rejected.json'
            claims = subprocess.run([sys.executable,'-m','Services.Benchmark.v3.acceptance',str(root),binding,
                                     str(receipts),str(rejected),'--simulation',str(simulation),'--external',str(external),
                                     '--external-binding',digest(package)],capture_output=True,timeout=180)
            self.assertEqual(claims.returncode, 2, claims.stderr)
            self.assertFalse(read(rejected)['eligible'])
            self.assertEqual(read(rejected)['dimensions'],conclusion['dimensions'])
            groups = conclusion['dimensions']['D5']['metrics']['rates']
            self.assertEqual(groups['real']['responses'], 0)
            self.assertEqual(groups['synthetic']['models'], 2)
            self.assertEqual(groups['synthetic']['sources'], 4)
            self.assertEqual(groups['synthetic']['responses'], 8)
            snapshot = Path(temp)/'snapshot.json'
            certificates = Path(temp)/'certificates'
            subprocess.run([sys.executable, '-m', 'Services.Benchmark.v3.acceptance', str(root), binding,
                            str(receipts), str(snapshot), '--simulation', str(simulation), '--snapshot', 'tester', 'current',
                            '--certificates', str(certificates)], check=True, capture_output=True, timeout=180)
            evidence = read(snapshot)
            self.assertEqual(evidence['responses'], conclusion['responses'])
            self.assertEqual(evidence['scale'], conclusion['irt'])
            self.assertEqual(evidence['dimensions'], {k:v for k,v in conclusion['dimensions'].items() if k!='D9'})
            archive = read(certificates/'certificates.json')
            self.assertEqual(archive['responses'], evidence['responses'])
            self.assertEqual(len(archive['outputs']), 2*len(batch))
            self.assertTrue(archive['entries'])
            self.assertEqual(archive['audited'], 0)
            from Services.Benchmark.v3.acceptance import replay_fields, reproduction
            rows = all_rows
            fields = replay_fields(binding, rows, conclusion['irt'], conclusion['dimensions'], {})
            logs = dict(snapshots=[evidence], kernel=archive['entries'])
            audit_status = reproduction(rows, tasks, logs, fields)
            self.assertEqual(audit_status['status'], '证据不足')
            self.assertIn('independent Lean execution', audit_status['missing'])
            from Services.Benchmark.v3.reproduce import compare
            second = dict(evidence, operator='reviewer', environment='other')
            def check_snapshots(other):
                pair = dict(logs, snapshots=[evidence, other])
                return reproduction(rows, tasks, pair, fields)
            self.assertIn('independent environments', check_snapshots(second)['missing'])
            self.assertIn('snapshot receipt mismatch:1', check_snapshots(second)['failures'])
            for field, alias in [('operator', 'ＴＥＳＴＥＲ'), ('environment', 'Ｃurrent')]:
                for name in (alias, ' new', 'new ', 'x\u200b', '', 1, None):
                    changed = {**second, field:name}
                    self.assertIn('independent environments', check_snapshots(changed)['missing'])
            first = dict(operator='tester', environment='current', binding=binding, evidence=evidence['evidence'],
                         discrete=evidence['responses'], report=dict(value=0.0))
            other = dict(first, operator='other', environment='test', report=dict(value=1e-5))
            self.assertFalse(compare(first, other)['matches'])
            self.assertFalse(compare(first, dict(other, operator='Ｔｅｓｔｅｒ'))['independent'])
            same = compare(first, dict(other, environment='ＣＵＲＲＥＮＴ'))
            self.assertFalse(same['independent'])
            self.assertEqual(same['tolerance'], 1e-6)
            self.assertEqual(same['mismatches'], ['report/value'])
            self.assertIn('kernel replay mismatch', reproduction(rows, tasks, logs, fields, {})['failures'])
            coverage = evidence['dimensions']['D4']
            self.assertIn('unregistered cell', coverage['missing'])
            self.assertEqual(coverage['metrics']['counts'], {'reference':0, 'target':0})
            self.assertEqual(coverage['metrics']['subscales']['melody'], {'reference':0, 'target':0})
            evidence['dimensions']['D4']['metrics']['counts']['target'] += 1
            self.assertIn('replay mismatch:0:dimensions', reproduction(rows, tasks, logs, fields)['failures'])
            next(iter(archive['entries'].values()))['names'] = []
            self.assertTrue(any(s.startswith('certificate mismatch:') for s in reproduction(rows, tasks, logs, fields)['failures']))
            with self.assertRaises(ValueError):
                train("ridge", manifest["records"])
            changed = read(root/'manifest.json')
            changed['roster'][0]['configuration'] = 'changed'
            (root/'manifest.json').unlink()
            save(root/'manifest.json', changed)
            with self.assertRaisesRegex(ValueError, 'manifest mismatch'):
                load(root, binding)
