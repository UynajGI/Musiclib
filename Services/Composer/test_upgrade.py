from copy import deepcopy
from fractions import Fraction as F
import json
import unittest

from Services.Composer import (Note, Plan, Rest, chord_tone_on_downbeat, compile_plan, current,
                               generator_certificate, music_rule, recheck, solve, verify, verify_plan)
from Services.Composer.generator_proof import replay_generator


class PublicImports(unittest.TestCase):
    def test_all_exports_resolve_and_keep_function_aliases(self):
        import Services.Composer as sdk
        from Services.Composer import canon, voicing

        self.assertEqual(len(sdk.__all__), len(set(sdk.__all__)))
        self.assertLessEqual(set(sdk.__all__), set(dir(sdk)))
        for name in sdk.__all__:
            with self.subTest(name=name):
                value = getattr(sdk, name)
                self.assertTrue(callable(value))
                self.assertIs(getattr(sdk, name), value)
        self.assertIs(sdk.solve_canon, canon.solve)
        self.assertIs(sdk.optimize_voicing, voicing.solve)
        with self.assertRaises(AttributeError):
            getattr(sdk, 'unknown_export')


def drum_audit_cases():
    from Services.Composer import build_score
    plan = Plan(key='C major',meter=(4,4),sections=[('A',2)],
                parts={'kit':(35,81),'top':(60,76),'ride':(35,81),'low':(43,50)})
    plan = plan.progression([(4,'V'),(4,'I')],cadence='perfectAuthentic')
    plan = plan.line('top',[Note(71,4),Note(72,4)]).line('low',[Note(43,4),Note(48,4)])
    plan = plan.accompany('kit','drums',pattern=[36,42,38,47])
    plan = plan.drum_line('ride',[Note(81,4),Rest(2),Note(51,2)]).texture('low','A','bass')
    plan = Plan.restore(json.loads(json.dumps(plan.data)))
    c = solve(plan,max_solutions=1).candidates[0]
    yield plan,c.score,c.harmony
    wrong = deepcopy(c.score)
    wrong['voices'][3][0]['pitch'] = build_score([[45]])['voices'][0][0]['pitch']
    yield plan,wrong,c.harmony


class DrumLines(unittest.TestCase):
    def test_harmony_uses_only_pitched_parts(self):
        from Services.Composer import evidence_coverage
        (p,score,h),(p2,wrong,h2) = drum_audit_cases()
        report = verify_plan(p,score,h)
        self.assertEqual(report['status'],'passed')
        self.assertEqual([r['actual'] for r in report['harmony']],[[71,43],[72,48]])
        coverage = evidence_coverage(p,score,h)
        self.assertEqual(coverage['compliance'],'passed')
        self.assertEqual({k for k in coverage['declarations'] if k.startswith('resolution_')},
                         {'resolution_1_1_checked','resolution_1_3_checked'})
        self.assertIn('actual_inversion',{r['kind'] for r in verify_plan(p2,wrong,h2)['violations']})
        bad = deepcopy(score)
        bad['voices'][0][0]['pitch'] = score['voices'][0][1]['pitch']
        self.assertIn('material',{r['kind'] for r in verify_plan(p,bad,h)['violations']})
        data = p.data
        del data['drum_parts']
        self.assertFalse(solve(Plan.restore(data)).feasible)
        for drums in (['kit','kit'],['unknown'],['kit','ride','top','low']):
            with self.assertRaisesRegex(ValueError,'drum parts'):
                Plan.restore(dict(p.data,drum_parts=drums))

    def test_fixed_drum_domain(self):
        plan = Plan(key='C major',meter=(1,4),sections=[('A',1)],parts={'kit':(0,127)})
        for key in (34,82,None,[36,38]):
            with self.assertRaisesRegex(ValueError,'drum key'):
                plan.drum_line('kit',[Note(key)])
        with self.assertRaisesRegex(ValueError,'percussion'):
            plan.drum_line('kit',[Note(60)]).ensemble({'kit':'violin'})


class FirstSpecies(unittest.TestCase):
    def test_pitch_enumeration(self):
        from itertools import product
        from Services.Composer import first_species_rows
        from Services.Composer.generator_check import midi

        cf = [60, 62, 60]
        domains = [[48, 53, 60, 67, 72], [64, 65, 66, 69, 71], [48, 60, 67, 72]]
        base = Plan(key='C major', meter=(3,4), sections=[('a',1)], parts={'cp':(48,72),'cf':(60,62)})
        base = base.line('cf', [Note(k) for k in cf]).line('cp', [Note(d) for d in domains])
        for motion, limit in [((0,24),3), ((2,2),2), ((3,7),2), ((0,24),1), ((25,30),3)]:
            plan = base.first_species('cp', cantus='cf', motion=motion, max_perfect=limit)
            scores = solve(plan, max_solutions=None, propagate=False)
            self.assertEqual(scores.record['stop'], 'exhausted')
            expected = sorted(list(map(midi, c.score['voices'][0])) for c in scores.candidates)
            result = first_species_rows(cf, domains, motion=motion, max_perfect=limit, max_solutions=None)
            self.assertEqual((result['stop'],result['complete']), ('exhausted',True))
            self.assertEqual(result['rows'], expected)
            for row in product(*domains):
                single = first_species_rows(cf, [[k] for k in row], motion=motion, max_perfect=limit)
                self.assertEqual(single['rows'], [list(row)] if list(row) in expected else [])

    def test_pitch_budgets_and_domains(self):
        from Services.Composer import first_species_rows

        args = dict(cantus=[60,62,60], domains=[[72,67,72],range(65,72),[67,72]],
                    motion=(0,24), max_perfect=3, max_solutions=None)
        full = first_species_rows(**args)
        self.assertGreater(len(full['rows']), 1)
        self.assertEqual(full['rows'], sorted(map(list,set(map(tuple,full['rows'])))))
        first = first_species_rows(**dict(args,max_solutions=1))
        self.assertEqual((first['stop'],first['complete'],first['rows']), ('max_solutions',False,full['rows'][:1]))
        for n in (0, 1, first['nodes'], full['nodes']-1):
            partial = first_species_rows(**args,max_nodes=n)
            self.assertEqual((partial['stop'],partial['complete'],partial['nodes']), ('max_nodes',False,n))
            self.assertEqual(partial['rows'],full['rows'][:len(partial['rows'])])
        self.assertEqual(first_species_rows(**args,max_nodes=full['nodes']),full)
        for change in (dict(cantus=[60]),dict(cantus=[60,True,60]),dict(cantus=[60,128,60]),
                       dict(domains=[[72],[71]]),dict(domains=[[72],[],[72]]),dict(domains=[[72],[True],[72]]),
                       dict(domains=[[72],[71],[-1]]),dict(max_perfect=False),dict(max_perfect=-1),
                       dict(motion=(1,0)),dict(motion=(0,True)),dict(motion=(1,)),dict(max_nodes=-1),
                       dict(max_nodes=False),dict(max_solutions=0),dict(max_solutions=True)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                first_species_rows(**dict(args,**change))

    def test_restore_requires_both_hard_rules(self):
        p = Plan(key='C major',meter=(3,4),sections=[('a',1)],parts={'cp':(65,76),'cf':(60,62)})
        p = p.line('cf',[Note(60),Note(62),Note(60)]).line('cp',[Note(72),Note(71),Note(72)])
        p = p.first_species('cp',cantus='cf',max_perfect=2,motion=(2,2))
        p = p.require(music_rule('custom','pitch','cp',allowed=[71,72]))
        data = json.loads(json.dumps(p.data))
        data['rules'].reverse()
        self.assertTrue(solve(Plan.restore(data)).feasible)
        for index,parts in enumerate((['cf','cp'],['cf'])):
            for change in (None,dict(severity='soft',weight=[1,1]),dict(section='a'),
                           dict(parts=parts),dict(allowed=[*p.data['rules'][index]['allowed'],6])):
                with self.subTest(index=index,change=change):
                    data = p.data
                    if change is None:
                        del data['rules'][index]
                    else:
                        data['rules'][index].update(change)
                    with self.assertRaisesRegex(ValueError,'first species rule'):
                        Plan.restore(data)

    def test_motion_and_direct_intervals(self):
        from Services.Composer import build_score, evidence_coverage
        from Services.Composer.generator_check import midi
        base = Plan(key='C major',meter=(3,4),sections=[('a',1)],parts={'cp':(65,76),'cf':(60,62)})
        base = base.line('cf',[Note(60),Note(62),Note(60)])
        p = base.line('cp',[Note([67,72]),Note([69,71]),Note(72)])
        p = p.first_species('cp',cantus='cf',max_perfect=2,motion=(2,2))
        for propagate in (True,False):
            r = solve(Plan.restore(p.data),propagate=propagate,max_solutions=None)
            self.assertEqual(r.record['stop'],'exhausted')
            self.assertEqual([list(map(midi,c.score['voices'][0])) for c in r.candidates],[[72,71,72]])
        c = r.candidates[0]
        coverage = evidence_coverage(p,c.score,c.harmony)
        self.assertEqual(coverage['compliance'],'passed')
        self.assertIn('first_species_checked',coverage['declarations'])
        for pitches,kind in [([67,69,72],'species_direct'),([72,69,72],'species_perfect'),
                             ([72,69,72],'species_motion'),([69,71,72],'species_boundary')]:
            score = deepcopy(c.score)
            for event,note in zip(score['voices'][0],build_score([pitches])['voices'][0]):
                event['pitch'] = note['pitch']
            report = verify_plan(p,score,c.harmony)
            self.assertIn(kind,[x['kind'] for x in report['violations']])
            self.assertIn('first_species_checked',generator_certificate(p,score,c.harmony)['expected'])
        for line in ([Note(72),Rest(),Note(72)],[Note(72,2),Note(71)]):
            invalid = base.line('cp',line).first_species('cp',cantus='cf',max_perfect=3,motion=(0,10))
            self.assertFalse(solve(invalid).feasible)
        for change in (dict(max_perfect=-1),dict(motion=[3,2]),dict(cantus='cp')):
            data = p.data
            data['first_species'].update(change)
            with self.assertRaises(ValueError):
                Plan.restore(data)


class Comparison(unittest.TestCase):
    def test_holdout_group_identity(self):
        from random import Random
        from examples.composer_holdout import cases, digest
        from examples.verify_holdout import check

        rng = Random(391)
        indices = list(range(12)) + list(range(24, 36))
        tasks = [dict(id=f'held-{family}-{i}', family=family, plan=plan.data, plan_sha256=digest(plan.data),
                      seeds=rng.sample(range(1000, 10000000), 10))
                 for i in indices for family, plan in cases(rng, i)]

        def reject(ids, problems, error):
            checksum = digest(problems)
            with self.assertRaisesRegex(ValueError, error):
                check(dict(indices=ids, problems=problems, sha256=checksum), dict(input_sha256=checksum, problems=[]))

        for invalid in (indices[:-1], indices[1:] + [25], indices[1:] + [True],
                        indices[1:] + [-1], indices[1:] + [240], None):
            reject(invalid, tasks, 'group indices')
        reject(indices, tasks[1:], 'incomplete task collection')
        reject(indices, tasks[:-1] + [tasks[0]], 'invalid holdout task group')
        reject(indices, [dict(tasks[0], family='other'), *tasks[1:]], 'invalid holdout task group')
        duplicate = dict(tasks[12], plan=tasks[0]['plan'], plan_sha256=tasks[0]['plan_sha256'])
        reject(indices, tasks[:12] + [duplicate] + tasks[13:], 'duplicate holdout plan')
        for field in ('key', 'root'):
            changed = deepcopy(tasks[0]['plan'])
            if field == 'key':
                changed['key'] = 'C minor'
            else:
                changed['rules'][0]['allowed'][0] += 1
            reject(indices, [dict(tasks[0], plan=changed, plan_sha256=digest(changed)), *tasks[1:]], 'tonality mismatch')

    def test_varied_holdout_keys_and_modal_rhythm(self):
        from random import Random
        from examples.composer_holdout import cases, digest
        from examples.verify_holdout import check, expected, signature
        from Services.Composer.comparison import _solve

        rng = Random(391)
        tasks = []
        keys = set()
        modes = set()
        for index in range(24):
            group = {family:plan.data for family,plan in cases(rng,index,varied=True)}
            self.assertEqual(len(group),12)
            keys.add(group['generate']['key'])
            for family,plan in group.items():
                tasks.append(dict(id=f'held-{family}-{index}',family=family,plan=plan,
                                  plan_sha256=digest(plan),seeds=rng.sample(range(1000,10000000),10)))
            target, = dict(expected(group,index))['mode']
            row = _solve(dict(plan=group['mode'],family='mode'),index,50000,30000)
            witness, = row['witnesses']
            self.assertEqual(signature(witness),target)
            line, = target[0]
            modes.add(tuple(p-line[0][0] for p,d in line))
            self.assertEqual(line[0][1].denominator,8)
            self.assertEqual(line[0][1]+line[1][1],2)
            self.assertEqual(sum(d for p,d in line),7)
        self.assertEqual(len(keys),24)
        self.assertEqual(len(modes),7)
        self.assertEqual(len({t['plan_sha256'] for t in tasks}),288)
        bundle = dict(problems=tasks,sha256=digest(tasks),rhythm_profile='paired-eighths-v1')
        for change in ('missing','unknown','indices','modal'):
            with self.subTest(change=change):
                bad = deepcopy(bundle)
                if change=='missing':
                    del bad['rhythm_profile']
                elif change=='unknown':
                    bad['rhythm_profile'] = 'unknown'
                elif change=='indices':
                    bad['indices'] = list(range(1,25))
                else:
                    task = next(t for t in bad['problems'] if t['family']=='mode')
                    line_data = task['plan']['lines']['x']
                    line_data[0]['duration'],line_data[1]['duration'] = line_data[1]['duration'],line_data[0]['duration']
                    task['plan_sha256'] = digest(task['plan'])
                    bad['sha256'] = digest(bad['problems'])
                with self.assertRaisesRegex(ValueError,'rhythm'):
                    check(bad,dict(input_sha256=bad['sha256'],problems=[]))

    def test_lexicographic_witness_verification(self):
        from Services.Composer.comparison import _checked_run, _solve
        plan = Plan(key='C major',meter=(1,4),sections=[('A',1)],parts={'x':(60,61)})
        plan = plan.prefer(music_rule('tonic','pitch','x',allowed=[60]),F(1,3))
        plan = plan.prefer(music_rule('upper','pitch','x',allowed=[61]),10).prioritize('tonic','upper')
        row = _solve(dict(plan=plan.data,family='generate'),0,50000,30000)
        checked = _checked_run(plan,json.loads(json.dumps(row)))
        self.assertTrue(checked['feasible'])
        self.assertEqual(checked['best_objective'],[[0,1],[10,1]])
        self.assertEqual(checked['best_cost'],[10,1])
        row['best'] = min(row['witnesses'],key=lambda w:F(*w['cost']))
        self.assertEqual(_checked_run(plan,row)['status'],'invalid_cost')
        row['witnesses'][0]['objective'] = [[999,1]]
        self.assertEqual(_checked_run(plan,row)['status'],'invalid_witness')

    def test_paired_verification(self):
        from Services.Composer.comparison import freeze, run, pair_results
        bundle = freeze(variants=1,seeds=1)
        first = run(bundle)
        second = run(bundle)
        paired = pair_results(bundle,first,second)
        self.assertEqual(paired['failed'],0)
        self.assertTrue(all(r['cost_delta']==[0,1] for r in paired['pairs']))
        second['problems'][0]['runs'].clear()
        second['problems'][1]['runs'][0]['best']['cost'] = [1,1]
        changed = pair_results(bundle,first,second)
        self.assertEqual(changed['failed'],2)
        self.assertEqual(changed['pairs'][0]['right']['status'],'missing')
        self.assertEqual(changed['pairs'][1]['right']['status'],'invalid_witness')
        self.assertEqual(changed['summary']['generate']['requested'],1)
        second['max_nodes'] += 1
        with self.assertRaisesRegex(ValueError,'different solver budgets'):
            pair_results(bundle,first,second)

    def test_task_collection(self):
        from Services.Composer.comparison import FAMILIES, freeze, run
        bundle = freeze(variants=1,seeds=2)
        self.assertEqual(len(bundle['problems']),12)
        self.assertEqual(bundle['sha256'],freeze(variants=1,seeds=2)['sha256'])
        report = run(json.loads(json.dumps(bundle)))
        self.assertEqual({p['family'] for p in report['problems']},set(FAMILIES))
        for p in report['problems']:
            first,second = p['runs']
            self.assertEqual(first['status'],'optimal_in_domain',p)
            self.assertGreater(first['solutions'],0)
            self.assertEqual(first['solutions'],second['solutions'])
            self.assertEqual({json.dumps(w,sort_keys=True) for w in first['witnesses']},
                             {json.dumps(w,sort_keys=True) for w in second['witnesses']})
        bundle['problems'][0]['plan']['bpm'] += 1
        with self.assertRaisesRegex(ValueError,'frozen task'):
            run(bundle)


class Benchmark(unittest.TestCase):
    def test_replayable_profiles(self):
        from Services.Composer.benchmark import build_case, run
        first = build_case(2,2,7)
        second = build_case(2,2,7)
        changed = build_case(2,2,8)
        self.assertEqual(first.raw,second.raw)
        self.assertNotEqual(first.raw,changed.raw)
        self.assertEqual(len({build_case(2,2,s).raw for s in range(10)}),10)
        report = run(sizes=((2,2),),repeats=2,seed=9,max_nodes=1000,timeout_ms=10000,cells=2)
        self.assertEqual(report['profile'],'composer-scale-v3')
        self.assertEqual([row['seed'] for row in report['cases'][0]['runs']],[9,10])
        self.assertEqual(report['cases'][0]['events'],4)
        self.assertEqual(len({row['plan_sha256'] for row in report['cases'][0]['runs']}),2)
        self.assertTrue(all(row['result']['status']=='feasible' and row['result']['evidence']=='passed'
                            for row in report['cases'][0]['runs']))
        self.assertTrue(all(row['result']['stop']=='max_solutions' for row in report['cases'][0]['runs']))
        from Services.Composer.benchmark import verify_witness
        for case in json.loads(json.dumps(report))['cases']:
            self.assertEqual(case['completed'],2,case['runs'])
            for row in case['runs']:
                self.assertEqual(verify_witness(row),'passed')
                self.assertEqual(len(row['result']['segments']),2)
                edit = row['result']['rewrite']
                self.assertNotEqual(edit['before'],edit['after'])
                self.assertEqual(edit['dependencies']['changed_events'],[edit['event']])
                self.assertEqual(edit['whole']['checked_bars'],2)
                self.assertIn('process_peak_bytes',row['result'])
                invalid = deepcopy(row)
                invalid['result']['rewrite']['after'] = edit['before']
                with self.assertRaisesRegex(ValueError,'rewrite'):
                    verify_witness(invalid)
                self.assertEqual(edit['whole']['dependencies']['changed_events'],['0:'+edit['event']])
                self.assertGreater(edit['whole']['dependencies']['reused_instances'],0)
                row['result']['witness']['score']['voices'][0][0]['pitch'] = None
                with self.assertRaisesRegex(ValueError,'witness'):
                    verify_witness(row)

    def test_boundaries_and_rewrite_positions(self):
        from Services.Composer.benchmark import run, verify_report, verify_witness
        for bar in (2,-1):
            report = run(sizes=((5,2),),repeats=1,cells=4,tasks=('fixed','joint','linked'),
                         rewrite_bar=bar,rewrite_voice=-1)
            self.assertEqual(verify_report(json.loads(json.dumps(report))),3)
            for case in report['cases']:
                row = case['runs'][0]
                edit = row['result']['rewrite']
                self.assertEqual((edit['bar'],edit['voice']),(bar%5,1))
                self.assertEqual(edit['whole']['dependencies']['changed_events'],[f"{bar%5}:{edit['event']}"])
                del edit['whole']
                with self.assertRaisesRegex(ValueError,'rewrite'):
                    verify_witness(row)
            linked = report['cases'][-1]['runs'][0]['result']
            self.assertEqual(len(linked['segments'][1]['incoming']),2)
            for line in linked['witness']['score']['voices']:
                self.assertTrue(all(a['pitch']['letter']!=b['pitch']['letter'] for a,b in zip(line,line[1:])))

    def test_missing_measurements(self):
        from Services.Composer.benchmark import run, verify_report
        report = run(sizes=((2,2),),repeats=1,tasks=('linked',),cells=2)
        case = report['cases'][0]
        case['runs'][0]['result']['segments'][1]['incoming'][0] += 1
        with self.assertRaisesRegex(ValueError,'boundary'):
            verify_report(report)
        case['runs'].clear()
        with self.assertRaisesRegex(ValueError,'runs'):
            verify_report(report)
        with self.assertRaisesRegex(ValueError,'location'):
            run(sizes=((2,2),),rewrite_bar=2)

    def test_budget(self):
        from Services.Composer.benchmark import run
        report = run(sizes=((2,2),),repeats=1,max_nodes=1)
        for case in report['cases']:
            self.assertEqual(case['completed'],0)
            self.assertEqual(case['budget_ratio'],1)
            self.assertIsNone(case['p95_first_feasible_s'])


def window_audit_cases():
    from Services.Composer import build_score
    plan = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'x':(48,72),'y':(48,72)})
    plan = plan.ensemble({'x':'flute','y':'violin'}).layers('A',minimum=2,maximum=2)
    return {name:(plan,build_score(voices),['I']) for name,voices in {
        'players':[[60,62],[55,55]],'range_bad':[[59,62],[55,55]],
        'layers_bad':[[60,62],[55,None]],'inactive_bad':[[None,None],[55,55]]}.items()}


class Coverage(unittest.TestCase):
    def test_pair_evidence_and_cost(self):
        from Services.Composer import build_score, evidence_coverage, parallel_perfect_rule
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'hi':(60,74),'bass':(45,59)})
        hard = plan.require(parallel_perfect_rule('palestrina'))
        soft = plan.prefer(parallel_perfect_rule('chorale'),F(2,3))
        moving = build_score([[60,62],[48,50]])
        for p, status, cost in [(hard,'failed',[0,1]),(soft,'passed',[2,3])]:
            result = evidence_coverage(p,moving,['I'])
            row, = result['rules']
            self.assertEqual((row['declaration'],row['count'],row['truth']),('pair_1_0_checked',1,False))
            self.assertEqual((result['compliance'],row['cost'],row['violations']),(status,cost,1))
            self.assertEqual(row['findings'][0]['start'],[1,1])
        good = evidence_coverage(hard,build_score([[60,62],[48,48]]),['I'])
        self.assertTrue(good['rules'][0]['truth'])
        for lines in ([[60,None],[48,50]],[[60,62],[dict(pitch=48,duration=[2,1])]]):
            empty = evidence_coverage(hard,build_score(lines),['I'])
            self.assertEqual(empty['compliance'],'incomplete')
            self.assertIsNone(empty['rules'][0]['truth'])
            self.assertIsNone(empty['rules'][0]['cost'])

    def test_chairs_polyphony_and_actual_bass(self):
        from Services.Composer import bass_on_root, build_score, evidence_coverage
        p = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'hi':(55,74),'bass':(45,59)})
        p = p.require(bass_on_root()).orchestrate({'hi':'flute','bass':'cello'}).polyphony()
        for notes, failed in [([[64,67],[48,48]],set()), ([[60,62],[48,50]],{'poly_0_1','root_1'}),
                              ([[55,55],[48,48]],{'chair_0'}), ([[64,64],[52,52]],{'bass','root_1'})]:
            result = evidence_coverage(p,build_score(notes),['I'])
            rows = {r['rule']['id']:r for r in result['rules']}
            self.assertEqual(set(rows),{'chair_0','chair_1','poly_0_1','bass','root_1'})
            self.assertEqual({name for name,r in rows.items() if not r['truth']},failed)
            self.assertEqual(result['compliance'],'failed' if failed else 'passed')
            self.assertEqual(rows['bass']['evidence'],'direct')
            self.assertEqual({r['declaration'] for r in rows.values()},
                             set(result['declarations'])-{'form_checked','allocation_checked'})

    def test_modal_path_evidence(self):
        from Services.Composer import build_score, evidence_coverage
        p = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'hi':(60,74)})
        score = build_score([[dict(pitch=60,source=dict(degree='a')),dict(pitch=62,source=dict(degree='b'))]])
        for cycle, truth in [(2,True),(1,False)]:
            modal = p.mode('hi',degrees={'a':0,'b':2},ascending=['a','b'],descending=['b','a'],
                           cycle=cycle,landing='a')
            row, = evidence_coverage(modal,score,['I'])['rules']
            self.assertEqual((row['declaration'],row['truth'],row['count']),('mode_checked',truth,2))
            self.assertEqual(row['instances'][1]['landing'],not truth)
        empty = evidence_coverage(modal,build_score([[None,None]]),['I'])
        self.assertEqual(empty['missing'],[dict(rule='mode',reason='no_applicable_events')])
        self.assertIsNone(empty['rules'][0]['truth'])

    def test_external_report_validation(self):
        from Services.Composer import evidence_coverage
        args = window_audit_cases()['players']
        cert = generator_certificate(*args)
        names = ['ComposerProof.' + name for name in cert['expected']]
        axioms = {name: [] for name in names}
        report = dict(cert, status='kernel_and_axioms_checked', axioms=axioms)
        coverage = evidence_coverage(*args, audit=json.loads(json.dumps(report)))
        self.assertEqual(coverage['audit'], 'external_report_checked')
        self.assertTrue(all(r['audit'] == coverage['audit'] for r in coverage['rules']))
        for invalid in ([], False, {}, dict(report, axioms=[]), dict(report, axioms={}),
                        dict(report, axioms=dict(axioms, extra=[])), dict(report, source='')):
            with self.assertRaisesRegex(ValueError, 'audit'):
                evidence_coverage(*args, audit=invalid)
        for value in (None, 'propext', [1], [[]], ['unexpected'], ['propext','propext']):
            with self.assertRaisesRegex(ValueError, 'audit'):
                evidence_coverage(*args, audit=dict(report, axioms={**axioms, names[0]:value}))

    def test_window_declarations(self):
        from Services.Composer import check_coverage, evidence_coverage
        for name,args in window_audit_cases().items():
            summary = evidence_coverage(*args)
            self.assertEqual(summary['compliance'],'failed' if name.endswith('_bad') else 'passed')
            self.assertEqual([r['audit'] for r in summary['rules']],['pending']*3)
            self.assertEqual([r['truth'] for r in summary['rules']],{
                'players':[True,True,True], 'range_bad':[True,False,True],
                'layers_bad':[False,True,True], 'inactive_bad':[False,False,True]}[name])
            cert = generator_certificate(*args)
            self.assertEqual(cert['program'],'failed' if name.endswith('_bad') else 'passed')
            self.assertTrue({'player_0_checked','player_1_checked','layers_0_checked'}<=set(cert['expected']))
            with self.assertRaisesRegex(ValueError,'declaration coverage'):
                check_coverage(args[0],cert['source'].replace('theorem layers_0_checked','theorem unrelated'))
        data = args[0].data
        del data['window_proof']
        legacy = generator_certificate(Plan.restore(data),*args[1:])
        self.assertNotIn('layers_0_checked',legacy['expected'])
        _,good,harmony = window_audit_cases()['players']
        incomplete = evidence_coverage(Plan.restore(data),good,harmony)
        self.assertEqual(incomplete['compliance'],'incomplete')
        self.assertEqual({m['reason'] for m in incomplete['missing']},{'missing_declaration'})

    def test_empty_and_false(self):
        from Services.Composer import evidence_coverage
        base = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'x':(60,64)})
        candidate = solve(base).candidates[0]
        self.assertEqual(evidence_coverage(base,candidate.score,['I'])['compliance'],'incomplete')
        plan = base.require(music_rule('step','melodic','x',allowed=[2]))
        empty = evidence_coverage(plan,candidate.score,['I'])
        self.assertEqual(empty['missing'][0]['reason'],'no_applicable_events')
        self.assertIsNone(empty['rules'][0]['truth'])
        score = solve(base.line('x',[Note(60),Note(62)])).candidates[0].score
        good = evidence_coverage(plan,score,['I'])
        self.assertEqual((good['compliance'],good['audit']),('passed','pending'))
        self.assertTrue(good['rules'][0]['truth'])
        score['voices'][0][1]['pitch']['letter'] = 'E'
        bad = evidence_coverage(plan,score,['I'])
        self.assertEqual(bad['compliance'],'failed')
        self.assertFalse(bad['rules'][0]['truth'])
        soft = base.prefer(music_rule('step','melodic','x',allowed=[2]),F(2,3))
        report = evidence_coverage(soft,score,['I'])
        self.assertEqual(report['rules'][0]['cost'],[2,3])
        self.assertFalse(report['rules'][0]['truth'])
        self.assertEqual(report['compliance'],'passed')
        with self.assertRaisesRegex(ValueError,'audit'):
            evidence_coverage(plan,score,['I'],audit=generator_certificate(plan,score,['I']))


class Performance(unittest.TestCase):
    def test_clock_and_breath(self):
        from Services.Composer import exchange
        base = Plan(key='C major',meter=(4,4),sections=[('A',1)],parts={'x':(60,60),'y':(67,67)})
        base = base.tempo(60).line('x',[Note(60)]*4).line('y',[Note(67),Note(67,3)])
        base = base.ensemble({'x':'clarinet_bb','y':'flute'})
        plan = base.perform(seed=8,jitter_ms=50,cues=[3],tempi=[(2,120)],velocity={'x':91})
        result = solve(plan)
        candidate = result.candidates[0]
        self.assertEqual(candidate.score,solve(base).candidates[0].score)
        self.assertEqual(candidate.evidence['cues'],[dict(beat=[3,1],seconds=[5,2])])
        clock = candidate.evidence['performance']
        self.assertEqual(clock[1]['start'],clock[5]['start'])
        self.assertEqual(clock[3]['stop'],clock[5]['stop'])
        self.assertEqual(clock[3]['stop'],[3,1])
        self.assertEqual(clock[0]['velocity'],91)
        self.assertEqual(candidate.evidence['players'][0]['velocity'],91)
        self.assertEqual(clock,solve(Plan.restore(json.loads(plan.raw))).candidates[0].evidence['performance'])
        altered = deepcopy(clock)
        altered[1]['start'] = [7,1]
        self.assertEqual(verify_plan(plan,candidate.score,candidate.harmony,performance=altered)['status'],'failed')
        version = current(result.select(candidate).commit())
        replay_generator(version,None)
        self.assertIn('performance_clock',exchange(version,'midi')[1]['losses'])
        self.assertFalse(solve(base.perform(seed=2,tempi=[(2,10)])).feasible)
        with self.assertRaisesRegex(ValueError,'tempo'):
            base.perform(seed=0,tempi=[(2,90),(1,60)])


class Lyrics(unittest.TestCase):
    def test_placement_revision_and_export(self):
        from xml.etree import ElementTree as ET
        from Services.Composer import evidence_coverage, exchange
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'song': (60, 62)})
        plan = base.rhythm('song', [[2], [Rest(), 1], [1, 1]]).lyrics('song', [(0, '晨'), (1, '光'), (3, '远')])
        result = solve(Plan.restore(plan.data), max_solutions=1)
        chosen, = result.candidates
        self.assertEqual([row['actual'] for row in chosen.evidence['lyrics']['song']], ['晨', '光', '远'])
        selection = result.select(chosen)
        version = current(selection.commit())
        proof = replay_generator(version, None)
        self.assertIn('lyric_text', proof['scope']['python_only'])
        self.assertIn('lyric_onsets_0_checked', proof['expected'])
        xml, _ = exchange(version, 'musicxml')
        self.assertEqual([n.text for n in ET.fromstring(xml).findall('.//lyric/text')], ['晨', '光', '远'])
        revision = selection.reopen(part='song', beats=(0, 2), fields=['pitch'])
        changed = solve(revision, max_solutions=4).candidates
        self.assertGreater(len(changed), 1)
        for c in changed:
            self.assertEqual(c.evidence['lyrics'], chosen.evidence['lyrics'])
        wrong = deepcopy(chosen.score)
        wrong['voices'][0][1]['source']['syllable'] = '雨'
        self.assertEqual(verify_plan(plan, wrong, chosen.harmony)['status'], 'failed')
        coverage = evidence_coverage(plan, wrong, chosen.harmony)
        row, = [r for r in coverage['rules'] if r['rule']['id'] == 'lyrics:song']
        self.assertEqual((row['truth'], row['violations']), (False, 1))
        onset, = [r for r in coverage['rules'] if r['declaration'] == 'lyric_onsets_0_checked']
        self.assertTrue(onset['truth'])
        wrong['voices'][0][1]['pitch'] = None
        coverage = evidence_coverage(plan, wrong, chosen.harmony)
        onset, = [r for r in coverage['rules'] if r['declaration'] == 'lyric_onsets_0_checked']
        self.assertFalse(onset['truth'])

    def test_cross_bar_and_invalid_positions(self):
        from xml.etree import ElementTree as ET
        from Services.Composer import exchange
        base = Plan(key='C major', meter=(2, 4), sections=[('A', 2)], parts={'song': (60, 60)})
        base = base.line('song', [Rest('1/2'), Note(60, '5/2'), Note(60)])
        plan = base.lyrics('song', [('1/2', '长'), (3, '音')])
        result = solve(plan)
        xml, _ = exchange(current(result.select(result.candidates[0]).commit()), 'musicxml')
        self.assertEqual([n.text for n in ET.fromstring(xml).findall('.//lyric/text')], ['长', '音'])
        for onset in (0, 2):
            self.assertFalse(solve(base.lyrics('song', [(onset, '错')])).feasible)
        for entries in ([], [(0, '')], [(4, '啊')], [(-1, '风')], [(1, '春'), (1, '雨')]):
            with self.assertRaises(ValueError):
                base.lyrics('song', entries)


class Exchange(unittest.TestCase):
    def test_multiport_and_drums(self):
        from io import BytesIO
        import mido
        from Services.Composer import build_score, exchange
        from Services.Composer.composer import decode_midi_score
        score = build_score([[60+i, None] for i in range(30)] + [[36,42],[None,None]])
        parts = [dict(program=i, drums=i>=30) for i in range(32)]
        raw, _ = exchange(dict(score=score,spec=dict(rules=[],instruments=parts)),'midi')
        tracks = mido.MidiFile(file=BytesIO(raw)).tracks
        ports = [next(m.port for m in t if m.type=='midi_port') for t in tracks]
        channels = [next(m.channel for m in t if m.type=='note_on') for t in tracks[:-1]]
        self.assertEqual(len(set(zip(ports,channels))),31)
        self.assertEqual(ports[-2:],[0,1])
        self.assertEqual(channels[-1],9)
        self.assertNotIn(9,channels[:-1])
        self.assertEqual(len(decode_midi_score(raw)['voices']),32)

    def test_xml_rest_segmentation(self):
        from Services.Composer import exchange
        from Services.Composer.composer import decode_score
        base = Plan(key='C major',meter=(4,4),sections=[('A',3)],parts={'x':(60,70)})
        for rests in ([Rest(5)], [Rest(4),Rest(1)]):
            result = solve(base.line('x',[*rests,Note(61,5),Note(68,2)]),max_solutions=1)
            raw,report = exchange(current(result.select(result.candidates[0]).commit()),'musicxml')
            voice, = decode_score(raw,'musicxml')['voices']
            self.assertEqual([e['duration'] for e in voice],[[4,1],[1,1],[5,1],[2,1]])
            self.assertEqual('rest_segmentation' in report['losses'],len(rests)==1)

    def test_projection(self):
        from xml.etree import ElementTree as ET
        from Services.Composer import exchange
        base = Plan(key='C major',meter=(4,4),sections=[('A',3)],parts={'x':(60,60)},
                    pickup=F(1,2),meter_changes={1:(3,4),2:(5,8)})
        result = solve(base.ensemble({'x':'clarinet_bb'}))
        version = current(result.select(result.candidates[0]).commit())
        raw, report = exchange(version,'musicxml')
        measures = ET.fromstring(raw).findall('part/measure')
        self.assertEqual(measures[0].get('implicit'),'yes')
        self.assertEqual([m.findtext('attributes/time/beats') for m in measures],['4','3','5'])
        self.assertNotIn('written_pitch',report['losses'])
        self.assertEqual(measures[0].findtext('attributes/transpose/chromatic'),'-2')
        self.assertEqual(measures[0].findtext('note/pitch/step'),'D')
        self.assertNotIn('meter_map',report['losses'])
        _, midi = exchange(version,'midi')
        self.assertTrue({'meter_map','pickup','enharmonic_spelling'} <= set(midi['losses']))
        tied = base.line('x',[Note(60,6)])
        tied_result = solve(tied)
        raw, _ = exchange(current(tied_result.select(tied_result.candidates[0]).commit()),'musicxml')
        root = ET.fromstring(raw)
        notes = root.findall('part/measure/note')
        self.assertEqual([n.findtext('duration') for n in notes],['1','6','5'])
        self.assertEqual([[t.get('type') for t in n.findall('tie')] for n in notes],
                         [['start'],['stop','start'],['stop']])
        from Services.Composer.composer import decode_score
        self.assertEqual(decode_score(raw,'musicxml')['voices'][0][0]['duration'],[6,1])
        notes[-1].find('pitch/step').text = 'D'
        with self.assertRaisesRegex(ValueError,'tie'):
            decode_score(ET.tostring(root),'musicxml')


def pedal_audit_cases():
    base = Plan(key='C major',meter=(4,4),sections=[('A',3)],parts={'chords':(60,71),'pedal':(48,72)})
    base = base.progression([(4,'I'),(4,'V'),(4,'I')]).accompany('chords','chord')
    plan = base.accompany('pedal','pedal_bass')
    candidate = solve(plan,max_solutions=1).candidates[0]
    score,harmony = candidate.score,candidate.harmony
    cases = {'pedal':(plan,score,harmony)}
    for name,voice,index,letter,octave in [('root',1,0,'E',3),('register',1,0,'C',5),('inversion',0,1,'B',4)]:
        changed = deepcopy(score)
        changed['voices'][voice][index]['pitch'] = dict(letter=letter,octave=octave,alter=0)
        cases[name] = plan,changed,harmony
    return cases


class Ensemble(unittest.TestCase):
    def test_independent_pedal(self):
        cases = pedal_audit_cases()
        plan,score,harmony = cases['pedal']
        self.assertEqual(verify_plan(plan,score,harmony)['status'],'passed')
        self.assertEqual(score['voices'][1][0]['duration'],[12,1])
        self.assertEqual(verify_plan(plan,score,harmony)['harmony'][1]['bass'],67)
        self.assertEqual(len(score['voices'][1]),1)
        small = Plan(key='C major',meter=(4,4),sections=[('A',3)],parts={'chords':(60,71),'pedal':(48,50)})
        small = small.progression([(4,'I'),(4,'V'),(4,'I')]).line('chords',[Note(k,4) for k in (60,67,60)])
        small = small.accompany('pedal','pedal_bass')
        for propagate in (True,False):
            result = solve(small,propagate=propagate,max_solutions=None)
            self.assertEqual(result.record['stop'],'exhausted')
            self.assertEqual(len(result.candidates),1)
            self.assertEqual(result.candidates[0].score['voices'][1],score['voices'][1])
        data = plan.data
        del data['pedal_bass']
        self.assertFalse(solve(Plan.restore(data)).feasible)
        data['pedal_bass'] = 'chords'
        with self.assertRaisesRegex(ValueError,'pedal bass'):
            Plan.restore(data)
        for name,rule in [('root','pedal_root'),('register','pedal_register'),('inversion','actual_inversion')]:
            self.assertIn(rule,[v['kind'] for v in verify_plan(*cases[name])['violations']])
        from Services.Composer import evidence_coverage
        for name,args in cases.items():
            coverage = evidence_coverage(*args)
            rows = {row['declaration']:row for row in coverage['rules']}
            self.assertEqual(set(rows),set(coverage['declarations'])-{'form_checked','allocation_checked'})
            self.assertEqual(rows['pedal_bass_checked']['truth'],name not in ('root','register'))
            self.assertEqual(rows['span_1_checked']['truth'],name!='inversion')
            self.assertEqual(coverage['compliance'],'passed' if name=='pedal' else 'failed')

    def test_players(self):
        base = Plan(key='C major', meter=(4,4), sections=[('A',1)], parts={'x':(60,60),'y':(74,74)})
        right = dict(instrument='piano',player='P',hand='right')
        self.assertFalse(solve(base.ensemble({'x':right,'y':right})).feasible)
        self.assertTrue(solve(base.ensemble({'x':dict(right,hand='left'),'y':right})).feasible)
        winds = dict(instrument='clarinet_bb',player='W')
        self.assertFalse(solve(base.ensemble({'x':winds,'y':dict(winds,instrument='flute')})).feasible)
        plan = base.ensemble({'x':winds,'y':'flute'})
        self.assertFalse(solve(plan.tempo(10)).feasible)
        result = solve(plan.tempo(20))
        good = result.candidates[0]
        self.assertEqual([(e['concert'],e['written']) for e in good.evidence['players']], [(60,62),(74,74)])
        project = result.select(good).commit()
        proof = replay_generator(current(project),None)
        self.assertIn('player_assignment',proof['scope']['python_only'])
        custom = dict(plan.data['ensemble']['x']['model'],range=[61,89])
        self.assertFalse(solve(base.ensemble({'x':'custom','y':'flute'},registry={'custom':custom})).feasible)
        silent = base.line('x',[Rest(4)]).ensemble({'x':'violin','y':'flute'})
        self.assertFalse(solve(silent).feasible)

    def test_instrument_changes(self):
        from Services.Composer import assign_players
        base = Plan(key='C major',meter=(4,4),sections=[('A',1)],parts={'x':(60,60),'y':(62,62)})
        base = base.tempo(60).perform(seed=3,tempi=[(2,120)])
        base = base.require(music_rule('tonic','pitch','x',allowed=[60]))
        base = base.line('x',[Note(60),Rest(3)]).line('y',[Rest(3),Note(62)])
        x = dict(player='W',instrument='flute',change_ms=1500)
        y = dict(player='W',instrument='clarinet_bb')
        plan = base.ensemble({'x':x,'y':y})
        result = solve(plan,max_solutions=1)
        chosen, = result.candidates
        change, = chosen.evidence['instrument_changes']
        self.assertEqual((change['available_ms'],change['required_ms'],change['valid']),([1500,1],1500,True))
        self.assertEqual((change['from_instrument'],change['to_instrument']),('flute','clarinet_bb'))
        replay_generator(current(result.select(chosen).commit()),None)
        slow = dict(x,change_ms=1501)
        short = base.ensemble({'x':slow,'y':y})
        self.assertFalse(solve(short).feasible)
        report = verify_plan(short,chosen.score,chosen.harmony)
        self.assertIn('instrument_change:W',[v['kind'] for v in report['violations']])
        self.assertFalse(report['instrument_changes'][0]['valid'])
        from Services.Composer import evidence_coverage
        for p,valid in [(plan,True),(short,False)]:
            summary = evidence_coverage(p,chosen.score,chosen.harmony)
            switch, = [r for r in summary['rules'] if r['declaration']=='switch_0_1_checked']
            self.assertEqual(switch['truth'],valid)
            self.assertIn('performance_clock',summary['scope']['projected'])
        fallback,record = assign_players(base,{'x':[slow],'y':[y,dict(y,player='Z')]})
        self.assertTrue(fallback.feasible)
        self.assertEqual(len(record['attempts']),2)
        self.assertIn('instrument_change:W',record['attempts'][0]['rules'])
        self.assertTrue(solve(base.ensemble({'x':slow,'y':dict(y,instrument='flute')})).feasible)
        for ms in (True,-1,1.5,None):
            with self.assertRaisesRegex(ValueError,'change_ms'):
                base.ensemble({'x':dict(x,change_ms=ms),'y':y})
        with self.assertRaisesRegex(ValueError,'change_ms'):
            base.ensemble({'x':x,'y':dict(y,change_ms=1000)})

    def test_workload_union_and_clock(self):
        from Services.Composer import evidence_coverage
        plan = Plan(key='C major', meter=(6, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (64, 64)})
        plan = plan.tempo(60).perform(seed=2, tempi=[(2, 120)])
        plan = plan.line('x', [Note(60, 2), Rest(4)]).line('y', [Rest(), Note(64), Rest(), Note(64, 2), Rest()])
        piano = dict(player='K', instrument='piano', hand='right')
        base = plan.ensemble({'x': piano, 'y': piano})
        limit = base.workload(player='K', window_ms=3000, max_active_ms=2500)
        result = solve(Plan.restore(limit.data), max_solutions=1)
        candidate, = result.candidates
        load = candidate.evidence['workloads']['K']
        self.assertEqual((load['start_ms'], load['stop_ms'], load['active_ms']), ([500, 1], [3500, 1], [2500, 1]))
        proof = replay_generator(current(result.select(candidate).commit()), None)
        self.assertIn('workload_0_checked', proof['expected'])
        self.assertIn('performance_clock', proof['scope']['projected'])
        short = limit.workload(player='K', window_ms=3000, max_active_ms=2499)
        self.assertFalse(solve(short).feasible)
        report = verify_plan(short, candidate.score, candidate.harmony)
        self.assertIn('workload:K', [v['kind'] for v in report['violations']])
        coverage = evidence_coverage(short, candidate.score, candidate.harmony)
        row, = [r for r in coverage['rules'] if r['rule']['id'] == 'workload:K']
        self.assertFalse(row['truth'])
        self.assertEqual(row['declaration'], 'workload_0_checked')
        for player, window, maximum in [('X', 3, 1), ('K', 3, 4), ('K', 0, 0), ('K', 2, True)]:
            with self.assertRaises(ValueError):
                base.workload(player=player, window_ms=window, max_active_ms=maximum)
        with self.assertRaises(ValueError):
            limit.ensemble({'x': 'flute', 'y': 'flute'})

    def test_workload_prunes_rhythms(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)}).tempo(60)
        plan = plan.rhythm('x', [[4], [1, Rest(2), 1]]).ensemble({'x': 'flute'})
        plan = plan.workload(player='x', window_ms=2000, max_active_ms=1000)
        result = solve(plan, max_solutions=5)
        chosen, = result.candidates
        self.assertEqual(chosen.evidence['workloads']['x']['active_ms'], [1000, 1])
        self.assertIsNone(chosen.score['voices'][0][1]['pitch'])

    def test_assign_and_double(self):
        from Services.Composer import assign_players
        plan = Plan(key='C major',meter=(3,4),sections=[('A',1)],parts={'x':(60,60),'y':(48,60)})
        plan = plan.line('x',[Note(60),Rest(),Note(60)]).lock('x',['pitch']).double('x','y',octaves=-1)
        choices = {'x':['violin'],'y':['flute','cello']}
        missing,record = assign_players(plan,choices,max_assignments=1)
        self.assertIsNone(missing)
        self.assertEqual(record['status'],'budget_exhausted')
        result,record = assign_players(plan,choices)
        self.assertEqual(record['status'],'feasible')
        self.assertEqual(len(record['attempts']),2)
        self.assertIn('player_range:y',record['attempts'][0]['rules'])
        chosen = result.candidates[0]
        self.assertEqual([x['concert'] for x in chosen.evidence['players']],[60,60,48,48])
        self.assertTrue(chosen.evidence['returns'][0]['valid'])
        self.assertIsNone(chosen.score['voices'][1][1]['pitch'])
        self.assertIn('return_0_checked',replay_generator(current(result.select(chosen).commit()),None)['expected'])
        invalid = Plan(key='C major',meter=(1,4),sections=[('A',1)],parts={'x':(60,60),'y':(60,60)})
        invalid = invalid.line('y',[Note(60)]).double('x','y',octaves=-1)
        failure,record = assign_players(invalid,choices)
        self.assertIsNone(failure)
        self.assertEqual(record['status'],'infeasible_in_domain')

    def test_patterns(self):
        base = Plan(key='C major',meter=(2,4),sections=[('A',2)],meter_changes={1:(3,4)},
                    parts={'x':(60,71),'y':(60,71),'z':(60,71),'d':(35,81)})
        with self.assertRaisesRegex(ValueError,'chord width'):
            base.accompany(['x','y','z'],'chord',pattern=[1,2])
        with self.assertRaisesRegex(ValueError,'pedal'):
            base.accompany('x','pedal',pattern=[1,3])
        base = base.accompany(['x','y','z'],'chord').accompany('d','drums')
        plan = base.ensemble({'x':'violin','y':'viola','z':'cello','d':'drums'})
        candidate = solve(plan).candidates[0]
        self.assertEqual(candidate.evidence['totals'],[[5,1]]*4)
        self.assertEqual([e['concert'] for e in candidate.evidence['players'] if e['part']=='d'],[36,42,38,42]*2)
        self.assertEqual([v[0]['pitch']['letter'] for v in candidate.score['voices'][:3]],['C','E','G'])


def media_audit_cases():
    plan = Plan(key='C major',meter=(2,4),sections=[('A',1),('B',1)],parts={'lead':(60,62),'pad':(48,48)})
    plan = plan.tempo(60).perform(seed=4,jitter_ms=35,tempi=[(2,120)])
    plan = plan.line('lead',[Note(60),Note([60,62]),Note(60),Note(62)])
    plan = plan.line('pad',[Rest(2),Rest(2)])
    plan = plan.media(fps=(24000,1001),cues=[('lead',3,60,(1,10))],edges=[('A','A'),('A','B')],path=['A','A','B'])
    result = solve(plan,max_solutions=None)
    candidate, = result.candidates
    bad = deepcopy(candidate.score)
    bad['voices'][0][1]['pitch']['letter'] = 'D'
    late = plan.tempo(55)
    return {'game':(plan,candidate.score,candidate.harmony),'seam':(plan,bad,candidate.harmony),
            'late':(late,candidate.score,candidate.harmony)}


class Media(unittest.TestCase):
    def test_frame_and_edges(self):
        from Services.Composer import evidence_coverage
        cases = media_audit_cases()
        plan,score,harmony = cases['game']
        report = verify_plan(plan,score,harmony)
        self.assertEqual(report['media']['duration'],[5,1])
        self.assertEqual(report['media']['cues'][0]['actual'],[60000,1001])
        self.assertEqual(report['media']['cues'][0]['error'],[60,1001])
        kinds = [row['rule']['kind'] for row in evidence_coverage(plan,score,harmony)['rules']]
        self.assertCountEqual(kinds, ['frame', 'transition', 'transition', 'material', 'material'])
        self.assertEqual(verify_plan(*cases['seam'])['status'],'failed')
        self.assertEqual(verify_plan(*cases['late'])['status'],'failed')
        self.assertFalse(solve(cases['late'][0]).feasible)
        with self.assertRaisesRegex(ValueError,'undeclared'):
            plan.media(fps=24,edges=[('A','B')],path=['B','A'])
        with self.assertRaisesRegex(ValueError,'frame cue'):
            plan.media(fps=24,cues=[('lead',4,96,0)])
        changed = plan.media(fps=24,cues=[('pad',0,0,0)])
        self.assertFalse(solve(changed).feasible)
        data = plan.data
        data['lines']['pad'][0]['duration'] = [3,1]
        data['lines']['pad'][1]['duration'] = [1,1]
        self.assertFalse(solve(Plan.restore(data)).feasible)
        for args in cases.values():
            self.assertIn('transition_1_checked',generator_certificate(*args)['expected'])


class Structure(unittest.TestCase):
    def test_bar_domains_and_layers(self):
        plan = Plan(key='C major',meter=(2,4),sections=[('intro',1),('A',1),('B',1)],
                    pickup=F(1,2),parts={'x':(60,60),'y':(67,67)})
        plan = plan.line('x',[Note(60,F(9,2))])
        plan = plan.rhythm_map('y',[[[Rest(F(1,2))]],[[Rest(2)],[1,1]],[[2],[Rest(2)]]])
        plan = plan.layers('A',minimum=2,maximum=2).layers('B',minimum=1,maximum=1)
        result = solve(plan,max_solutions=None)
        chosen, = result.candidates
        self.assertEqual([e['duration'] for e in chosen.score['voices'][1]],[[1,2],[1,1],[1,1],[2,1]])
        self.assertEqual([w['count'] for w in chosen.evidence['layers']],[2,2,1])
        bad = deepcopy(chosen.score)
        bad['voices'][1][-1]['pitch'] = bad['voices'][1][1]['pitch']
        report = verify_plan(plan,bad,chosen.harmony)
        self.assertIn('sounding_parts',[v['kind'] for v in report['violations']])
        proof = replay_generator(current(result.select(chosen).commit()),None)
        self.assertNotIn('rhythm_map',proof['scope']['python_only'])
        self.assertIn('rhythm_boundaries', proof['scope']['projected'])
        self.assertEqual([name for name in proof['expected'] if name.startswith('rhythm_')],
                         [f'rhythm_1_{bar}_checked' for bar in range(3)])
        self.assertIn('layers_0_checked',proof['expected'])
        self.assertIn('layers_1_checked',proof['expected'])
        with self.assertRaisesRegex(ValueError,'bar 0'):
            plan.rhythm_map('y',[[[1]],[[1,1]],[[2]]])

    def test_figured(self):
        base = Plan(key='C major', meter=(3,4), sections=[('A',1)], parts={p:(40,79) for p in 'satb'})
        base = base.line('s',[Note(72),Note([74,78]),Note(72)])
        for p,k in zip('atb',(64,55,48)):
            base = base.line(p,[Note(k,3)])
        self.assertFalse(solve(base.progression([(3,'I')],chorale=True)).feasible)
        plan = base.progression([(3,'I')],chorale='figured')
        result = solve(plan,max_solutions=None)
        good, = result.candidates
        self.assertEqual(good.score['voices'][0][1]['pitch']['letter'],'D')
        bad = deepcopy(good.score)
        bad['voices'][0][1]['pitch']['letter'] = 'F'
        self.assertIn('figure_resolution',[v['kind'] for v in verify_plan(plan,bad,['I'])['violations']])
        self.assertIn('figure_motion', generator_certificate(plan,good.score,['I'])['scope']['python_only'])

    def test_long_return_backtrack(self):
        from Services.Composer import parallel_perfect_rule
        form = {'I':{'opening':{'head':1,'continuation':63}},'II':{'finale':{'bridge':62,'return':1,'end':1}}}
        plan = Plan.movements(key='C major',meter=(1,4),movements=form,parts={'x':(60,96),'y':(48,76)},
                              rules=[parallel_perfect_rule('palestrina')])
        middle = [Note(64+(i%4)) for i in range(125)]
        plan = plan.line('x',[Note([67,69],id='head'),*middle,Note([67,69],id='return'),Note([81,93])])
        plan = plan.line('y',[Note(60),Note(60,125),Note(60),Note([62,74])])
        plan = plan.share('x',source='I/opening/head',target='II/finale/return',fields=['theme'])
        options = dict(order='segmented',max_solutions=None)
        full = solve(plan,**options)
        boundaries = [b for b in full.record['section_boundaries'] if b['section']=='II/finale/end']
        self.assertEqual([b['events']['return']['pitches'] for b in boundaries],[[67],[69]])
        self.assertTrue(any(d['rule']=='parallel-perfect' for d in full.record['deletions']))
        self.assertEqual(len(full.candidates),4)
        for candidate in full.candidates:
            self.assertEqual(candidate.assignment['p:head'],69)
            self.assertEqual(candidate.assignment['p:return'],69)
            self.assertEqual(candidate.evidence,verify_plan(plan,candidate.score,candidate.harmony))
        paused = solve(plan,**options,max_nodes=boundaries[0]['node'],save_state=True)
        self.assertEqual(paused.record['stop'],'max_nodes')
        resumed = solve(plan,**options,resume=json.loads(json.dumps(paused.checkpoint)))
        self.assertEqual(resumed.record['stop'],'exhausted')
        self.assertEqual(resumed.record['branches'],full.record['branches'])
        self.assertEqual(resumed.record['section_boundaries'],full.record['section_boundaries'])
        self.assertEqual([c.score for c in resumed.candidates],[c.score for c in full.candidates])
        plain = solve(plan,**options,propagate=False)
        self.assertEqual([c.score for c in plain.candidates],[c.score for c in full.candidates])

    def test_independent_sections_with_bounded_return_backtrack(self):
        from Services.Composer import parallel_perfect_rule

        parts = {'x': (60, 84), 'y': (48, 72)}
        rules = [parallel_perfect_rule('palestrina')]
        form = {'I': {'opening': {'theme': 1, 'development': 2}, 'finale': {'return': 1, 'end': 1}}}
        plan = Plan.movements(key='C major', meter=(1, 4), parts=parts, movements=form, rules=rules)
        upper_line = [Note([67, 69], id='theme'), Note(64, id='link'), Note(65, id='bridge'),
                      Note([67, 69], id='return'), Note(81, id='end')]
        lower_line = [Note(pitch, id=f'bass{i}') for i, pitch in enumerate((60, 60, 60, 60, 62))]
        plan = plan.line('x', upper_line).line('y', lower_line)
        plan = plan.share('x', source='I/opening/theme', target='I/finale/return', fields=['theme'])
        target_attacks = 5
        plan = plan.density('x', 'I', minimum=target_attacks, maximum=target_attacks)
        opening = Plan(key='C major', meter=(1, 4), sections=[('theme', 1), ('development', 2)],
                       parts=parts, rules=rules)
        opening = opening.line('x', upper_line[:3]).line('y', lower_line[:3])
        choices = sorted(solve(opening, max_solutions=None).candidates, key=lambda c: c.assignment['p:theme'])
        self.assertEqual([c.assignment['p:theme'] for c in choices], [67, 69])

        def compose(backtracks):
            trace = []
            for candidate in choices[:backtracks + 1]:
                theme = candidate.assignment['p:theme']
                upper, lower = candidate.score['voices']
                boundary = [upper[-1], lower[-1]]
                incoming = [event['pitch'] for event in boundary]
                finale = Plan(key='C major', meter=(1, 4), sections=[('boundary', 1), ('return', 1), ('end', 1)],
                              parts=parts, rules=rules)
                finale = finale.line('x', [Note(incoming[0], id=upper[-1]['id']), Note(theme, id='return'), upper_line[-1]])
                finale = finale.line('y', [Note(incoming[1], id=lower[-1]['id']), *lower_line[3:]])
                remaining = target_attacks - sum(e['pitch'] is not None for e in upper)
                finale = finale.density('x', 'return', minimum=remaining - 1, maximum=remaining - 1)
                result = solve(finale, max_solutions=None)
                trace.append(dict(theme=theme, frozen=plan.span('I/opening/development'),
                                  reopened=plan.span('I/opening/theme') if trace else None,
                                  incoming=boundary, remaining=remaining, stop=result.record['stop']))
                if not result.candidates:
                    self.assertTrue(any(d['rule'] == 'parallel-perfect' for d in result.record['deletions']))
                    continue
                tail, = result.candidates
                self.assertEqual([v[0] for v in tail.score['voices']], boundary)
                return [left + right[1:] for left, right in zip(candidate.score['voices'], tail.score['voices'],
                                                               strict=True)], trace
            return None, trace

        blocked, first = compose(0)
        self.assertIsNone(blocked)
        self.assertEqual([step['theme'] for step in first], [67])
        voices, trace = compose(1)
        self.assertEqual(trace[:1], first)
        self.assertEqual([step['theme'] for step in trace], [67, 69])
        self.assertEqual(trace[0]['incoming'], trace[1]['incoming'])
        self.assertIsNone(trace[0]['reopened'])
        self.assertEqual(trace[1]['reopened'], (0, 1))
        self.assertEqual(trace[1]['frozen'], (1, 3))
        self.assertEqual([step['remaining'] for step in trace], [2, 2])
        start, stop = trace[1]['frozen']
        from Services.Composer.composer import _time_voice
        for old, new in zip(choices[0].score['voices'], voices, strict=True):
            frozen = [(a, b, e) for a, b, e in _time_voice(old) if a < stop and b > start]
            self.assertEqual(len(frozen), 2)
            self.assertEqual(frozen, [(a, b, e) for a, b, e in _time_voice(new) if a < stop and b > start])
        reference, = solve(plan, order='segmented', max_solutions=None).candidates
        self.assertEqual(voices, reference.score['voices'])
        score = dict(reference.score, voices=voices)
        report = verify_plan(plan, score, reference.harmony)
        self.assertEqual(report['status'], 'passed')
        self.assertEqual(report['densities'][0]['attacks'], 5)
        changed = deepcopy(score)
        changed['voices'][0][3]['pitch'] = choices[0].score['voices'][0][0]['pitch']
        self.assertIn('return', [v['kind'] for v in verify_plan(plan, changed, reference.harmony)['violations']])

    def test_restore_groups(self):
        plan = Plan.movements(key='C major',meter=(1,4),parts={'x':(60,62)},
                              movements={'I':{'A':{'a':1,'b':2}},'II':{'B':{'a':2}}})
        self.assertEqual(Plan.restore(plan.data).span('II'),(3,5))
        for field,value in [('end',3),('start',False),('path','II')]:
            data = plan.data
            data['groups'][0][field] = value
            with self.assertRaisesRegex(ValueError,'movement groups'):
                Plan.restore(data)
        data = plan.data
        data['sections'][0][1] += 1
        with self.assertRaisesRegex(ValueError,'section lengths'):
            Plan.restore(data)

    def test_development_dependencies(self):
        plan = Plan(key='C major',meter=(2,4),sections=[(p,1) for p in 'ABCD'],parts={'x':(60,62)})
        plan = plan.rhythm_map('x',[[[1,1]],[[2]],[[2]],[[2]]])
        plan = plan.develop('x',(1,2),at=4,stretch=2).media(fps=24,edges=[('C','D')])
        result = solve(plan,max_solutions=1)
        chosen, = result.candidates
        for index,beat in [(1,1),(4,6)]:
            edit = result.select(chosen).reopen(part='x',beats=(beat,beat+1),fields=['pitch'])
            bad = deepcopy(chosen.score)
            note = bad['voices'][0][index]['pitch']
            note.update(letter='D' if note['letter']=='C' else 'C',alter=0)
            delta = recheck(edit,bad,chosen.harmony)
            self.assertEqual(delta['report'],verify_plan(edit,bad,chosen.harmony))
            self.assertEqual(delta['report']['status'],'failed')
            self.assertEqual(delta['dependencies']['affected_sections'],[['x',s] for s in 'ACD'])
            with self.assertRaisesRegex(ValueError,'harmony count'):
                recheck(edit,bad,chosen.harmony[:-1])

    def test_nested_dependencies(self):
        movements = {'I':{'A':{'a':1}},'II':{'B':{'b':1},'other':{'d':1}},'III':{'C':{'c':1}}}
        plan = Plan.movements(key='C major',meter=(1,4),movements=movements,parts={'x':(60,62)})
        plan = plan.rhythm('x',[[Note([60,62])]]).share('x',source='I',target='II/B',fields=['theme'])
        plan = plan.share('x',source='II/B/b',target='III',fields=['theme'])
        result = solve(plan,max_solutions=1)
        parent, = result.candidates
        edit = result.select(parent).reopen(part='x',beats=(0,1),fields=['pitch'])
        changed = deepcopy(parent.score)
        note = changed['voices'][0][0]['pitch']
        note['letter'] = 'C' if note['letter']=='D' else 'D'
        delta = recheck(edit,changed,parent.harmony)
        self.assertEqual(delta['report'],verify_plan(edit,changed,parent.harmony))
        self.assertIn('return',[v['kind'] for v in delta['report']['violations']])
        self.assertEqual(delta['dependencies']['affected_sections'],
                         [['x',s] for s in ('I','I/A','I/A/a','II','II/B','II/B/b','III','III/C','III/C/c')])
        self.assertEqual([c.score for c in solve(edit,max_solutions=None).candidates],[parent.score])

    def test_movements(self):
        plan = Plan.movements(key='C major',meter=(2,4),parts={'x':(60,62)},
                              movements={'I':{'A':{'a':1}},'II':{'B':{'b':1},'A':{'a':1}}})
        plan = plan.rhythm('x',[[Note(60,2)],[Note(60),Note(62)]])
        plan = plan.share('x',source='I',target='II/A',fields=['theme'])
        plan = plan.density('x','I',minimum=2,maximum=2).density('x','II',minimum=3,maximum=3)
        self.assertEqual(plan.span('II'),(2,6))
        result = solve(plan,order='segmented',max_solutions=None)
        chosen, = result.candidates
        self.assertEqual([row['attacks'] for row in chosen.evidence['densities']],[2,3])
        proof = replay_generator(current(result.select(chosen).commit()),None)
        self.assertIn('density_1_checked',proof['expected'])
        bad = deepcopy(chosen.score)
        bad['voices'][0][-1]['pitch'] = None
        self.assertIn('attack_count',[v['kind'] for v in verify_plan(plan,bad,chosen.harmony)['violations']])


class LocalGrammar(unittest.TestCase):
    def test_weighted_sampling_keeps_exact_tickets_and_branch_times(self):
        from random import Random
        from Services.Composer import Grammar

        options = [[[1, 3], 'C(1/3) C(2/3)'], [[1, 2], 'R(1)'], [[1, 6], 'C(1/2)']]
        grammar = Grammar.bar(1, options)
        self.assertEqual([row['probability'] for row in grammar.expand()], [[2, 5], [3, 5]])
        for seed in range(24):
            ticket = Random(seed).randrange(6)
            if ticket == 5:
                with self.assertRaisesRegex(ValueError, 'length'):
                    grammar.sample(seed=seed, attempts=1)
                continue
            _, trace = grammar.sample(seed=seed, attempts=1)
            index = int(ticket >= 2)
            self.assertEqual(trace['tree'], [['bar', index, 0]])
            self.assertEqual(trace['branch_probability'], options[index][0])
        options[1][0] = [0, 1]
        with self.assertRaisesRegex(ValueError, 'positive production weight'):
            grammar.sample(seed=1)

    def test_bounded_sampling(self):
        from Services.Composer import Grammar
        grammar = Grammar(4,{'bar':[[1,'beat beat beat beat']],
                             'beat':[[1,'A(1/2) C(1/2)'],[3,'C(1)'],[1,'R(1)',{'section':'B'}]]},limit=20)
        with self.assertRaisesRegex(ValueError,'expansion budget'):
            grammar.expand()
        frozen,record = grammar.sample(seed=91)
        self.assertEqual((frozen,record),grammar.sample(seed=91))
        self.assertEqual(record['events'],frozen.expand()[0]['events'])
        self.assertFalse(any(role=='R' for role,_ in record['events']))
        count = sum(i==1 for name,i,_ in record['tree'] if name=='beat')
        self.assertEqual(F(*record['branch_probability']),F(3**count,4**4))
        invalid = Grammar.bar(1,[[1,'A(1)']])
        with self.assertRaisesRegex(ValueError,'sampling budget'):
            invalid.sample(seed=1,attempts=3)
        plan = Plan(key='D major',meter=(4,4),sections=[('A',1)],parts={'x':(58,72)})
        result = solve(plan.propose('x',frozen,hard=True),max_solutions=1)
        self.assertTrue(result.feasible)

    def test_multiline_rules_and_provenance(self):
        from Services.Composer import Grammar
        source = '''; (rule (ignored) ())
(rule (line)
    (sub ; hidden ) (
     C4) 1) (rule (sub) (R4) 2)
(rule (sub) (C4) 1) (rule (unused Y) (x (Y)) 1)'''
        g = Grammar.from_improvisor(source,start='line',length=2,version='lines')
        rows = g.expand()
        self.assertEqual([r['source_lines'] for r in rows],[[2,4],[2,5]])
        self.assertEqual([r['probability'] for r in rows],[[2,3],[1,3]])
        selected,trace = g.sample(seed=7)
        self.assertIn(trace['source_lines'],[[2,4],[2,5]])
        self.assertEqual(selected.expand()[0]['source_lines'],trace['source_lines'])
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'x':(59,64)})
        plan = plan.harmony(['I']).propose('x',selected,hard=True)
        stored = Plan.restore(plan.data).data['grammars'][0]['grammar']
        self.assertEqual(Grammar(**stored).expand()[0]['source_lines'],trace['source_lines'])
        for broken,number in [(source+'\n(rule (sub)',6), (source+'\n)',6),
                              (source.replace('unused','sub'),5), (source.replace('(R4) 2','(R4) 0'),4),
                              (source.replace('(sub ;','(missing ;'),2)]:
            with self.assertRaisesRegex(ValueError,f'line {number}'):
                Grammar.from_improvisor(broken,start='line',length=2,version='bad')

    def test_recursive_slots(self):
        from Services.Composer import Grammar
        source = '''(base (P 0) () 1)
(rule (P Y) (one (P (- Y 120))) 1)
(rule (P Y) (two (P (- Y 240))) 3)
(rule (one) (C4) 1)
(rule (two) (C8 R8 C4) 1)'''
        g = Grammar.from_improvisor(source,start='P',length=2,version='slot-v1')
        rows = g.expand()
        self.assertEqual([r['probability'] for r in rows],[[1,16],[3,16],[3,4]])
        self.assertEqual([r['source_lines'] for r in rows],[[2,4,2,4],[2,4,3,5],[3,5]])
        wrapped = source.replace('(P (- Y 120))) 1)', '(P\n (- Y 120))) 1)')
        self.assertEqual(Grammar.from_improvisor(wrapped,start='P',length=2,version='v').expand()[0]['source_lines'],
                         [2,5,2,5])
        self.assertEqual([len(r['events']) for r in rows],[2,3,3])
        self.assertEqual(rows[1]['events'][-1],['R',[1,2]])
        selected,trace = g.sample(seed=5)
        self.assertEqual(g.sample(seed=5)[1],trace)
        base = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'x':(59,64)})
        plan = Plan.restore(base.harmony(['I']).propose('x',selected,hard=True).data)
        c, = solve(plan,max_solutions=1).candidates
        self.assertEqual(verify_plan(plan,c.score,c.harmony)['status'],'passed')
        for bad in (source.replace('Y 120','Y 0'),source.replace('(- Y','(- X'),
                    source.replace('(base (P 0) () 1)',''),source.replace('Y 240','Y -1')):
            with self.assertRaises(ValueError):
                Grammar.from_improvisor(bad,start='P',length=2,version='bad')
        for length in (0,F(1,7)):
            with self.assertRaises(ValueError):
                Grammar.from_improvisor(source,start='P',length=length,version='bad')
        with self.assertRaisesRegex(ValueError,'budget'):
            Grammar.from_improvisor(source,start='P',length=1000,limit=10,version='bad')

    def test_import_and_solve(self):
        from Services.Composer import Grammar
        source = '''(rule (line) (sub C4) 0.5)
(rule (line) (C4. R8) 0.5)
(rule (sub) (C8/3 C8/3 A8/3) 3)
(rule (sub) (C4) 1)
(rule (other Y) (sub (other (- Y 120))) 1.0)'''
        g = Grammar.from_improvisor(source,start='line',length=2,version='local-1')
        rows = g.expand()
        self.assertEqual([r['probability'] for r in rows],[[3,8],[1,8],[1,2]])
        self.assertEqual(rows[0]['events'][-2],['A',[1,3]])
        self.assertEqual(rows[-1]['events'],[['C',[3,2]],['R',[1,2]]])
        base = Plan(key='C major',meter=(2,4),sections=[('A',1)],parts={'x':(59,64)})
        plan = base.harmony(['I']).propose('x',g,hard=True)
        result = solve(Plan.restore(plan.data),seed=8,max_solutions=1)
        candidate, = result.candidates
        self.assertEqual(verify_plan(plan,candidate.score,candidate.harmony)['status'],'passed')
        self.assertIn('grammar_0_checked',generator_certificate(plan,candidate.score,candidate.harmony)['expected'])
        for name in ('other','undefined'):
            with self.assertRaisesRegex(ValueError,'production'):
                Grammar.from_improvisor(source,start=name,length=2,version='local-1')
        with self.assertRaisesRegex(ValueError,'weight'):
            Grammar.from_improvisor('(rule (line) (X2) 0)',start='line',length=2,version='local-1')


class Materials(unittest.TestCase):
    def test_all_interval_rows(self):
        from Services.Composer import all_interval_rows, generate
        first = all_interval_rows()['rows'][0]
        self.assertEqual(first[0], 0)
        self.assertEqual(sorted(first), list(range(12)))
        self.assertEqual(sorted((b-a)%12 for a,b in zip(first, first[1:])), list(range(1,12)))
        version = current(generate('serial',material=dict(row=first),count=1))
        self.assertEqual(verify(version['score'],version['spec'])['status'],'passed')
        pattern = first[:3]+[None]*8+[first[-1]]
        rows = all_interval_rows(pattern,max_solutions=2)['rows']
        self.assertEqual(len(rows),2)
        self.assertTrue(all(r[:3]==first[:3] and r[-1]==first[-1] for r in rows))
        impossible = all_interval_rows([0,1,2]+[None]*9)
        self.assertTrue(impossible['complete'])
        self.assertEqual(impossible['rows'],[])
        paused = all_interval_rows(max_nodes=1)
        self.assertEqual(paused['stop'],'max_nodes')
        self.assertFalse(paused['complete'])

    def test_resolve_pattern(self):
        from Services.Composer import Chord, Relative, resolve_pattern
        from Services.Composer.composer import _midi_pitch
        line = [Note(Relative('degree',3),F(1,2)),Rest(F(1,2)),Note(Relative('chord',4)),
                Note(Relative('previous',-1))]
        settings = dict(key='C major', harmony=['I',Chord('V7'),'I'], width=1, low=60)
        resolved = resolve_pattern(line,**settings)
        self.assertEqual([_midi_pitch(e.pitch) for e in resolved if isinstance(e,Note)],[64,65,64])
        self.assertEqual(resolved[2].origin[-1]['slot'],1)
        self.assertEqual(resolved[1],line[1])
        with self.assertRaisesRegex(ValueError,'previous'):
            resolve_pattern(line[-1:],**settings)
        with self.assertRaisesRegex(ValueError,'chord position'):
            resolve_pattern(line[2:3],**settings)
        with self.assertRaisesRegex(ValueError,'harmonic span'):
            resolve_pattern(line+[Rest(1)],**settings)


class Objectives(unittest.TestCase):
    def test_priority_overrides_sum(self):
        plan = Plan(key='C major',meter=(1,4),sections=[('A',1)],parts={'x':(60,61)})
        plan = plan.prefer(music_rule('tonic','pitch','x',allowed=[60]),F(1,3))
        plan = plan.prefer(music_rule('upper','pitch','x',allowed=[61]),10)
        summed = solve(plan,max_solutions=None)
        self.assertEqual(summed.best_explored[0].cost,F(1,3))
        ordered = plan.prioritize('tonic','upper')
        result = solve(ordered,max_solutions=None)
        self.assertEqual(result.record['status'],'optimal_in_domain')
        chosen, = result.best_explored
        self.assertEqual(chosen.objective,(0,10))
        self.assertEqual(chosen.cost,10)
        self.assertEqual({r.objective for r in result.candidates},{(0,10),(F(1,3),0)})
        proof = replay_generator(current(result.select(chosen).commit()),None)
        self.assertIn('lexicographic_objective',proof['scope']['python_only'])
        joined = solve(plan.prioritize(['tonic','upper']),max_solutions=None)
        self.assertEqual(summed.best_explored[0].score,joined.best_explored[0].score)
        for missing in [('tonic',),('tonic','tonic'),('tonic','unknown')]:
            with self.assertRaisesRegex(ValueError,'priorities'):
                plan.prioritize(*missing)


class Search(unittest.TestCase):
    def test_cli_rejects_empty_checkpoint(self):
        import subprocess
        import sys
        from pathlib import Path
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as directory:
            root = Path(directory)
            plan = Plan(key='C major',meter=(1,4),sections=[('A',1)],parts={'x':(60,60)})
            (root/'plan.json').write_text(json.dumps(plan.data),encoding='utf-8')
            (root/'checkpoint.json').write_text('null',encoding='utf-8')
            output = root/'piece.json'
            ran = subprocess.run([sys.executable,'-m','Services.Composer.cli','solve',
                                  str(root/'plan.json'),str(output),'--resume',str(root/'checkpoint.json')],
                                 capture_output=True,text=True)
            self.assertEqual(ran.returncode,2,ran.stdout)
            self.assertIn('checkpoint object',ran.stderr)
            self.assertFalse(output.exists())

    def setUp(self):
        base = Plan(key='C major', meter=(2,4), sections=[('A',1)], parts={'x':(60,64)})
        self.plan = base.rhythm('x', [[Note([60,62],2)], [Note([60,62]),Note([61,63])]])
        self.plan = self.plan.harmony(['I','V']).require(chord_tone_on_downbeat('x'))

    def test_joint_domains(self):
        expected = {(n, pitch, chord, end) for pitch, chord in [(60,'I'),(62,'V')]
                    for n, end in [(0,None),(1,61),(1,63)]}
        for order, prefix in [('left_to_right','r:'), ('harmony_first','h:'), ('melody_first','m:')]:
            for propagation in (True,False):
                result = solve(self.plan, order=order, max_solutions=None, propagate=propagation)
                self.assertTrue(result.record['branches'][0]['variable'].startswith(prefix))
                actual = {(a['r:x:0'],a['p:g:x:0:0'],a['h:0'],a.get('p:g:x:0:1'))
                          for a in [x.assignment for x in result.candidates]}
                self.assertEqual(actual, expected)

    def test_dependency_reuse(self):
        plan = Plan(key='C major', meter=(1,4), sections=[('A',1),('B',1),('C',1)], parts={'x':(60,64)})
        plan = plan.share('x',source='A',target='C',fields=['pitch'])
        plan = plan.require(music_rule('all','pitch','x',allowed=[60,62]))
        plan = plan.require(music_rule('middle','pitch','x',allowed=[60]),section='B')
        result = solve(plan)
        parent = result.select(result.candidates[0])
        edit = parent.reopen(part='x',beats=(0,1),fields=['pitch'])
        bad = deepcopy(parent.candidate.score)
        bad['voices'][0][0]['pitch']['letter'] = 'E'
        delta = recheck(edit,bad,parent.candidate.harmony)
        self.assertEqual(delta['report'], verify_plan(edit,bad,parent.candidate.harmony))
        self.assertIn('return',[v['kind'] for v in delta['report']['violations']])
        self.assertEqual(delta['dependencies']['affected_sections'], [['x','A'],['x','C']])
        self.assertEqual(delta['dependencies']['reused_rules'], ['middle'])
        self.assertEqual(delta['dependencies']['recomputed_instances'], 1)
        self.assertEqual(delta['dependencies']['reused_instances'], 3)

    def test_two_resumes_after_solution_limits(self):
        from itertools import product
        from Services.Composer.generator_check import midi
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1),('B',1)],parts={'x':(60,61)})
        plan = plan.rhythm('x',[[2],[1,1]]).share('x',source='A',target='B',fields=['theme'])
        plan = plan.prefer(music_rule('tonic','pitch','x',allowed=[60]),F(1,3))
        expected = {keys: F(2*keys.count(61),3) for n in (1,2) for keys in product((60,61),repeat=n)}
        orders = ('melody_first','harmony_first','segmented','left_to_right','smallest_domain')
        for order, propagate in product(orders, (True,False)):
            with self.subTest(order=order,propagate=propagate):
                options = dict(order=order,propagate=propagate,seed=7)
                full = solve(plan,**options,max_solutions=None)
                state = None
                for limit in (1,2):
                    partial = solve(plan,**options,max_solutions=limit,resume=state,save_state=True)
                    self.assertEqual(partial.record['stop'],'max_solutions')
                    self.assertEqual(partial.candidates,full.candidates[:limit])
                    state = json.loads(json.dumps(partial.checkpoint,sort_keys=True))
                final = solve(plan,**options,max_solutions=None,resume=state)
                self.assertEqual(final.record,full.record)
                self.assertEqual(final.candidates,full.candidates)
                self.assertEqual(final.record['stop'],'exhausted')
                self.assertEqual(len(final.candidates),len(expected))
                actual = {}
                for row in final.candidates:
                    pitches = tuple(map(midi, row.score['voices'][0]))
                    half = len(pitches)//2
                    self.assertEqual(pitches[:half],pitches[half:])
                    actual[pitches[:half]] = row.cost
                self.assertEqual(actual,expected)

    def test_resume(self):
        from itertools import product
        from Services.Composer.composer import digest

        orders = ('melody_first','harmony_first','segmented','left_to_right','smallest_domain')
        for order, propagate in product(orders, (True, False)):
            options = dict(seed=7, order=order, propagate=propagate, max_solutions=None)
            full = solve(self.plan, **options)
            paused = solve(self.plan, **options, max_nodes=4, save_state=True)
            state = json.loads(json.dumps(paused.checkpoint, sort_keys=True))
            resumed = solve(self.plan, **options, resume=state)
            self.assertEqual(resumed.record, full.record)
            self.assertEqual(resumed.candidates, full.candidates)
            with self.assertRaisesRegex(ValueError,'checkpoint'):
                solve(self.plan.tempo(80), **options, resume=state)
            with self.assertRaisesRegex(ValueError,'checkpoint'):
                solve(self.plan, **dict(options,seed=8), resume=state)
            other_order = orders[(orders.index(order) + 1) % len(orders)]
            for change in (dict(order=other_order), dict(propagate=not propagate)):
                with self.assertRaisesRegex(ValueError, 'checkpoint problem or strategy'):
                    solve(self.plan, **{**options, **change}, resume=state)
            for field, value in [('version', 2), ('links', [['A', 'B', {}]])]:
                invalid = dict(state, **{field: value})
                del invalid['checksum']
                invalid['checksum'] = digest(invalid)
                with self.assertRaisesRegex(ValueError, 'checkpoint'):
                    solve(self.plan, **options, resume=invalid)
            state['random'][1][1] += 1
            with self.assertRaisesRegex(ValueError,'checkpoint'):
                solve(self.plan, **options, resume=state)
        stopped = solve(self.plan, cancel=lambda: True, save_state=True)
        self.assertEqual(stopped.record['stop'], 'cancelled')
        self.assertEqual(solve(self.plan, resume=stopped.checkpoint).record, solve(self.plan).record)


class Binding(unittest.TestCase):
    def test_tied_material_fit_and_provenance(self):
        from Services.Composer import build_score
        notes = [dict(pitch=60, duration=[2,3], velocity=67, tie=t) for t in ('start','continue','stop')]
        source = build_score([notes+[None]])
        before = deepcopy(source)
        ids = [e['id'] for e in source['voices'][0][:3]]
        for mode, beats, durations in [('loop',4,[[2,1],[1,1],[1,1]]), ('crop',1,[[1,1]])]:
            base = Plan(key='C major',meter=(beats,4),sections=[('A',1)],parts={'x':(60,65)})
            plan = base.bind('x',score=source,fit=mode)
            result = solve(Plan.restore(json.loads(plan.raw)))
            c = result.candidates[0]
            line = c.score['voices'][0]
            self.assertEqual([e['duration'] for e in line],durations)
            self.assertFalse(any('tie' in e for e in line))
            self.assertEqual(line[-1]['velocity'],67)
            mapping = c.evidence['bindings']['x']['events']
            self.assertEqual(mapping[-1]['source_ids'],ids)
            self.assertEqual(mapping[-1]['trimmed'],[1,1])
            self.assertEqual(mapping[-1]['cycle'],int(mode=='loop'))
            replay_generator(current(result.select(c).commit()),None)
            bad = plan.data
            bad['bindings']['x']['events'][0]['source_ids'].pop()
            with self.assertRaisesRegex(ValueError,'material binding'):
                Plan.restore(bad)
        self.assertEqual(source,before)
        base = Plan(key='C major',meter=(4,4),sections=[('A',1)],parts={'x':(60,65)})
        for row in ([notes[0]], [notes[2]], [notes[0],None], [notes[0],dict(notes[2],pitch=61)],
                    [dict(notes[0],pitch=None),dict(notes[2],pitch=None)], [notes[0],dict(notes[2],velocity=68)]):
            with self.subTest(row=row), self.assertRaisesRegex(ValueError,'source tie'):
                base.bind('x',score=build_score([row]),fit='loop')

    def test_adapt_and_replay(self):
        from Services.Composer import build_score
        base = Plan(key='C major',meter=(2,4),sections=[('A',2)],parts={'x':(60,65),'y':(60,65)},
                    pickup=F(1,2),meter_changes={1:(3,4)})
        source = build_score([[dict(pitch=60,duration=[1,1],velocity=67),None]])
        before = deepcopy(source)
        with self.assertRaisesRegex(ValueError,'exact fit'):
            base.bind('x',score=source)
        with self.assertRaisesRegex(ValueError,'crop'):
            base.bind('x',score=source,fit='crop')
        plan = base.bind('x',score=source,fit='loop').bind('y',score=source,fit='pad')
        result = solve(Plan.restore(json.loads(plan.raw)))
        candidate = result.candidates[0]
        self.assertEqual(source,before)
        a,b = candidate.score['voices']
        self.assertEqual(len(set(e['id'] for e in a+b)),7)
        self.assertEqual(a[2]['velocity'],67)
        self.assertEqual(a[-1]['duration'],[1,2])
        self.assertEqual(b[-1]['duration'],[3,2])
        self.assertIsNone(b[-1]['pitch'])
        events = candidate.evidence['bindings']['x']['events']
        self.assertEqual([e['cycle'] for e in events],[0,0,1,1])
        self.assertEqual(events[-1]['trimmed'],[1,2])
        proof = replay_generator(current(result.select(candidate).commit()),None)
        self.assertIn('material_binding',proof['scope']['python_only'])
        bad = plan.data
        bad['bindings']['x']['events'][0]['source'] = 'changed'
        with self.assertRaisesRegex(ValueError,'material binding'):
            Plan.restore(bad)
        cropped = base.bind('x',score=build_score([[60,61,62,63,64]]),fit='crop')
        self.assertEqual(solve(cropped).candidates[0].score['voices'][0][-1]['duration'],[1,2])


class MeterMap(unittest.TestCase):
    def test_frame_boundaries(self):
        from Services.Composer import build_score
        base = Plan(key='C major',meter=(1,4),sections=[('A',4)],parts={'x':(60,72),'y':(48,60)})
        plan = base.require(chord_tone_on_downbeat('x'))
        score = build_score([[dict(pitch=60,duration=[2,1]),None,64],[48,50,None,52]])
        report = verify_plan(plan,score,['I']*4)
        self.assertEqual([r['actual'] for r in report['harmony']],[[60,48],[60,50],[],[64,52]])
        self.assertEqual([v['bar'] for v in report['violations'] if v['kind']=='downbeat'],[2])
        short = build_score([[60,62],[48,50,52,53]])
        report = verify_plan(plan,short,['I']*4)
        self.assertEqual([r['actual'] for r in report['harmony']],[[60,48],[62,50],[52],[53]])
        self.assertEqual([v['bar'] for v in report['violations'] if v['kind']=='downbeat'],[1,2,3])
        self.assertEqual([v['start'] for v in report['parallels']],[[1,1]])

    def setUp(self):
        self.base = Plan(key='C major', meter=(4,4), sections=[('intro',1), ('A',1), ('B',1)],
                         parts={'x': (60,64)}, pickup=F(1,2), meter_changes={1:(3,4), 2:(5,8)})

    def test_restore_and_tamper(self):
        plan = Plan.restore(json.loads(self.base.raw))
        self.assertEqual(plan.boundaries, (0, F(1,2), F(7,2), 6))
        bad = plan.data
        bad['boundaries'][2] = [3,1]
        with self.assertRaises(ValueError):
            Plan.restore(bad)
        with self.assertRaises(ValueError):
            self.base.line('x', [Note(60,12)])
        with self.assertRaises(ValueError):
            self.base.progression([(1,'I'), (5,'I')], keys={'A':'D major'})
        for version in (1,2):
            legacy = Plan(key='C major', meter=(1,4), sections=[('A',2)], parts={'x':(60,60)})
            restored = Plan.restore(dict(legacy.data, version=version))
            self.assertEqual(restored.boundaries, (0,1,2))
            result = solve(restored)
            project = result.select(result.candidates[0]).commit()
            self.assertEqual(replay_generator(current(project), None)['program'], 'passed')

    def test_edit_and_replay(self):
        plan = self.base.line('x', [Note(62,F(1,2)), Note(60,F(10,3),'held'), Note([60,64],F(13,6))])
        plan = plan.require(chord_tone_on_downbeat('x'))
        result = solve(plan, order='segmented', max_solutions=None)
        self.assertEqual(len(result.candidates), 2)
        parent = result.select(next(x for x in result.candidates if x.score['voices'][0][-1]['pitch']['letter']=='C'))
        project = parent.commit()
        self.assertEqual(verify(current(project)['score'], current(project)['spec'])['status'], 'passed')
        self.assertIn('held', parent.candidate.evidence['form'][2]['connections']['x'])
        with self.assertRaises(ValueError):
            parent.reopen(part='x', beats=(5,7), fields=['pitch'])
        edit = parent.reopen(part='x', beats=(F(7,2),6), fields=['pitch'])
        revised = solve(edit, max_solutions=None)
        changed = next(x for x in revised.candidates if x.score['voices'][0][-1]['pitch']['letter']=='E')
        self.assertEqual(recheck(edit, changed.score, changed.harmony)['report'], changed.evidence)
        revised.select(changed).commit(project)
        self.assertEqual(replay_generator(current(project), current(project,'v1'))['program'], 'passed')
        bad = deepcopy(changed.score)
        bad['voices'][0][1]['pitch']['letter'] = 'D'
        report = verify_plan(edit, bad, changed.harmony)
        incremental = recheck(edit, bad, changed.harmony)
        self.assertEqual(incremental['report'], report)
        self.assertEqual(incremental['dependencies']['affected_sections'], [['x','A'], ['x','B']])
        self.assertIn(2, [v['bar'] for v in report['violations'] if v['kind']=='downbeat'])
        self.assertIn('expectedBeats : Duration := NNRat.divNat 6 1', generator_certificate(plan, changed.score, changed.harmony)['source'])

    def test_rhythm_alternatives(self):
        plan = self.base.rhythm('x', [[Rest(F(1,2))], [Note(60,3)], [Note(62,3)],
                                      [Note(64,F(5,2))], [Note(60,1), Rest(F(3,2))]])
        plan = plan.require(chord_tone_on_downbeat('x')).require(music_rule('third','pitch','x',allowed=[64]), section='B')
        self.assertEqual([len(opts) for opts in compile_plan(plan).rhythm.values()], [1,2,2])
        for propagation in (False,True):
            result = solve(plan, propagate=propagation, max_solutions=None)
            chosen, = result.candidates
            self.assertEqual(chosen.evidence['totals'], [[6,1]])
            self.assertEqual(chosen.evidence['formal_rules'][0]['checks'][0]['start'], [7,2])
