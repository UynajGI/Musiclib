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

    def test_registered_precision_subgroups(self):
        from Services.Benchmark.v3.acceptance import reliability
        from Services.Benchmark.v3.evidence import register
        records = [dict(id=i, axes=dict(level='L1' if i % 10 < 2 else 'L3', voices='solo')) for i in range(400)]
        rows = [dict(id=i, work=i, family=f, form='reference' if i < 200 else 'target',
                     audit=dict(success=int(i % 10 != 0))) for i in range(400) for f in ('a', 'b')]
        def measure(groups):
            return reliability(rows, {}, {}, [], None, dict(precision_subgroups=groups), records)
        selector = dict(voices='solo', level='L1')
        report = measure([selector, dict(voices='four')])
        rates = report['metrics']['rates']
        label = 'subgroup:level=L1,voices=solo'
        self.assertEqual(rates[label]['n'], 160)
        self.assertEqual(rates[label]['runs'], 5000)
        self.assertEqual(rates[label]['families'], 2)
        self.assertIn('subgroup:voices=four interval', report['missing'])
        self.assertEqual(set(reliability(rows, {}, {}, [], None)['metrics']['rates']), {'all','reference','target'})
        for row in rows:
            if row['id'] % 10 < 2:
                row['audit']['success'] = int(row['family'] == 'a')
        self.assertIn(label+' precision', measure([selector])['failures'])
        for bad in ([], [{}], [dict(level='bad')], [dict(other='L1')], [selector, dict(level='L1', voices='solo')]):
            with self.assertRaisesRegex(ValueError, 'precision subgroup'):
                register([], dict(precision_subgroups=bad))

    def test_panel_identity_and_blinding(self):
        from Services.Benchmark.v3.human import experts, listening, panel
        people = [dict(id=p, role='expert', consent=True, retention='year', compensation='paid',
                       anonymization='coded', background='composition') for p in 'abc']
        for name in (1, [], ' ', ' d', 'd ', 'A', 'Ａ'):
            with self.subTest(name=name), self.assertRaises(ValueError):
                panel([*people, dict(people[0], id=name)], 'expert')
        cases = {k:dict(id='one', work='w', score=dict(voices=[]), audit=dict(success=1)) for k in 'xy'}
        protocol = dict(panel=[dict(people[0], role='listener')], render='r', loudness='l',
                        randomization='r', presentation='p')
        vote = dict(case='x', blind=True, decision=None, votes=dict.fromkeys('abc', 1))
        for invalid in (vote, *(dict(vote, independent=v) for v in (1, 'true', 'false', False, None, [True]))):
            with self.assertRaisesRegex(ValueError, 'independent'):
                experts(dict(panel=people, judgments=[invalid]), cases)
        for blind in (1, 'false'):
            with self.assertRaises(ValueError):
                experts(dict(panel=people, judgments=[dict(vote, blind=blind, independent=True)]), cases)
            pair = dict(left='x', right='y', preferred='x', listener='a', blind=blind)
            with self.assertRaises(ValueError):
                listening(dict(protocol, judgments=[pair]), cases, 10, 214)

    def test_verified_injection_targets(self):
        from Services.Benchmark.v3.acceptance import robustness
        source = next(r for r in synthetic(20, 315) if r['split'] == 'dev')
        task = item(dict(source, kind='constrained_generation'))
        tasks = {source['id']:task}
        legal = source['score']
        upper = task['input']['register'][1]
        expected = [dict(rule='range', event=legal['voices'][0][i]['id']) for i in (3, 4)]
        one = dict(kind='single', id=source['id'], legal=legal, changed=inject(legal, [3], upper+1),
                   expected=expected[:1])
        two = dict(one, kind='multiple', changed=inject(legal, [3, 4], upper+1), expected=expected)
        _, results = robustness(tasks, [one, two])
        self.assertEqual([len(row['targets']) for row in results], [1, 2])
        self.assertEqual([row['misses'] for row in results], [[], []])
        for bad in (dict(two, changed=legal), dict(two, changed=one['changed']), dict(two, kind='single'),
                    dict(one, expected=expected[1:]), dict(one, expected=expected[:1]*2),
                    dict(one, changed=inject(legal, [3], upper)), dict(one, changed=two['changed']),
                    dict(two, expected=[expected[0], dict(expected[1], rule='unknown')])):
            with self.subTest(expected=bad['expected']), self.assertRaises(ValueError):
                robustness(tasks, [bad])
        report, results = robustness(tasks, [dict(two, legal=one['changed'])])
        self.assertEqual(results, [])
        self.assertEqual(report['status'], '未通过')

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

    def test_separate_registered_samples(self):
        from Services.Benchmark.v3.bank import score_response
        from Services.Benchmark.v3.human import experts
        groups = ['primary', 'natural', 'diagnostic']
        samples, cases, judgments = {}, {}, []
        panel = [dict(id=p, role='expert', consent=True, retention='year', compensation='paid',
                      anonymization='coded', background='composition') for p in 'abc']
        for r, sample in zip(synthetic(10, 315)[5:8], groups, strict=True):
            task = item(dict(r, kind='constrained_generation', level='L1'))
            score = inject(r['score'], [3], 100) if sample == 'diagnostic' else r['score']
            audit = score_response(task, score)
            name = digest([r['id'], score])
            samples[sample] = [dict(id=r['id'], lineage='m')]
            cases[name] = dict(id=r['id'], work=r['work'], lineages=['m'], score=score, audit=audit)
            errors = [dict(rule='range', events=[score['voices'][0][3]['id']])] if not audit['success'] else []
            judgments.append(dict(case=name, sample=sample, independent=True, blind=True,
                                  votes={p:audit['success'] for p in 'abc'}, decision=audit['success'],
                                  adjudication='reviewed', errors=errors))
        data = dict(panel=panel, judgments=judgments)
        result = experts(data, cases, samples)
        self.assertEqual(result['cases'], 1)
        self.assertEqual(result['natural']['estimate'], 1.)
        self.assertEqual(result['location_f1']['cases'], 1)
        self.assertEqual(result['category_f1']['cases'], 1)
        for subset in (judgments[:-1], judgments+[judgments[1]],
                       [dict(judgments[0], independent=1), *judgments[1:]],
                       [dict(judgments[0], sample='other'), *judgments[1:]],
                       [*judgments[:2], dict(judgments[2], sample='natural')]):
            with self.assertRaises(ValueError):
                experts(dict(data, judgments=subset), cases, samples)
        with self.assertRaises(ValueError):
            experts(data, cases, dict(samples, diagnostic=samples['natural']))
        unresolved = dict(data, judgments=[dict(row, decision=None, adjudication=None) for row in judgments])
        pending = experts(unresolved, cases, samples)
        self.assertEqual(pending['unresolved'], 1)
        self.assertEqual(pending['natural_unresolved'], 1)
        self.assertEqual(pending['diagnostic_unresolved'], 1)
        self.assertEqual(pending['total'], 3)
        self.assertEqual(pending['cases'], 1)
        self.assertEqual(pending['category_f1']['cases'], 0)
        self.assertIsNone(pending['natural']['ci'])
        self.assertEqual(len(pending['sensitivity_analysis']), 2)
        from Services.Benchmark.v3.acceptance import validity, diagnosis
        report = validity({'experts':unresolved}, cases, {}, {'expert_samples':samples})
        self.assertIn('unresolved expert judgments', report['missing'])
        report = diagnosis([], pending, [], [], [])
        self.assertIn('unresolved diagnostic judgments', report['missing'])

    def test_expert_sharp_bounds(self):
        from itertools import product
        from Services.Benchmark.v3.human import experts, sharp_bounds
        panel = [dict(id=p, role='expert', consent=True, retention='year', compensation='paid',
                      anonymization='coded', background='composition') for p in 'abc']
        judgments, cases = [], {}
        for i, auto in enumerate([1, 0, 0, 0, 1, 1]):
            cases[i] = dict(work=str(i), score=dict(voices=[]), audit=dict(success=auto))
            judgments.append(dict(case=i, independent=True, blind=True, votes={p:auto for p in 'abc'},
                                  decision=auto if i < 2 else None, adjudication='reviewed' if i < 2 else None,
                                  errors=[]))
        result = experts(dict(panel=panel, judgments=judgments), cases)
        self.assertEqual(result['unresolved'], 4)
        for name in ('sensitivity', 'specificity'):
            self.assertEqual(result['sharp_bounds'][name], dict(lower=1/3, upper=1., undefined_possible=False))
            self.assertEqual(sorted(row[name]['estimate'] for row in result['sensitivity_analysis']), [.6, 1.])
        for resolved in ([], [(1, 1)], [(0, 0)], [(1, 0), (0, 1)], [(1, 1), (0, 0)]):
            for n in range(5):
                for pending in product((0, 1), repeat=n):
                    bounds = sharp_bounds(resolved, pending)
                    for truth, name in enumerate(('specificity', 'sensitivity')):
                        estimates = []
                        for labels in product((0, 1), repeat=n):
                            rows = resolved + list(zip(pending, labels, strict=True))
                            group = [auto for auto, label in rows if label == truth]
                            if group:
                                estimates.append(group.count(truth) / len(group))
                        self.assertEqual(bounds[name], dict(lower=min(estimates, default=None),
                                                            upper=max(estimates, default=None),
                                                            undefined_possible=len(estimates) < 2**n))

    def test_two_review_panels(self):
        from Services.Benchmark.v3.acceptance import representativeness
        axes = dict(task='local_edit', extent='bars', voices='solo')
        settings = dict(frame={k:{v:1.} for k,v in axes.items()},
                        reviewers=dict(designers=['a'], practitioners=['b', 'c']))
        records = [dict(id=str(i), split='target', axes=axes, collection=str(i%3),
                        origin='score' if i<6 else 'synthetic') for i in range(10)]
        for record in records[:6]:
            record.update(work=record['id'], license='test', uri='urn:test:'+record['id'], permission='test terms',
                          training=False, evaluation=True, permission_evidence={})
            for scope in ('training', 'evaluation'):
                claim = dict(work=record['work'], scope=scope, allowed=record[scope], uri=record['uri'],
                             statement='Test data: evaluation only, training prohibited')
                record['permission_evidence'][scope] = dict(claim, sha256=digest(claim))
        rows = [dict(id=r['id'], audit=dict(success=1), lineage='m', family='f', work=r['id']) for r in records]
        votes = {r['id']:dict(a=False, b=True, c=r['id']!='0') for r in records}
        def result(v):
            return representativeness(records, settings, v, rows)
        report = result(votes)
        self.assertEqual(report['status'], '通过', report)
        review = report['metrics']['review']
        self.assertEqual(review['external']['estimate'], .9)
        self.assertEqual(len(review['disagreement']), 9)
        self.assertEqual(review['divided']['practitioners'], 1)
        self.assertEqual(result({k:True for k in votes})['status'], '证据不足')
        self.assertEqual(result({k:dict(a=True) for k in votes})['status'], '证据不足')
        votes['1']['c'] = False
        self.assertEqual(result(votes)['status'], '未通过')
        for name in ('A', 'Ａ', 'Ｂ', ' x', 'x ', 'x\u200b', '', None, 1):
            settings['reviewers']['practitioners'] = ['b', 'c', name]
            with self.subTest(name=name), self.assertRaises(ValueError):
                result(votes)

    def test_coverage_checks_source_prompt_and_response_roster(self):
        from Services.Benchmark.v3.acceptance import coverage, coverage_provenance
        from Services.Benchmark.v3.learners import train
        from Services.Benchmark.v3.pilot import evaluate
        from Services.Benchmark.v3.registry import PILOT_CORE
        bank = synthetic(600, 315)
        records = [r for r in bank if r['split'] in ('reference', 'target')]
        for i, record in enumerate(records):
            record['axes'] = dict(ability='melody', tradition='western_tonal', task=record['kind'],
                                  extent='bars', voices='solo', level=record['level'])
            record['difficulty'] = 'easy' if i < 120 else 'hard'
        tasks = {r['id']:item(r) for r in records}
        cell = records[0]['axes']
        settings = dict(core=PILOT_CORE, challenge=[], inapplicable=[])
        roster = [dict(lineage='m', assigned=list(tasks))]
        model = train('markov', [r for r in bank if r['split']=='train'])
        answers = evaluate(model, list(tasks.values()), 'first', None)
        rows = [dict(row, lineage='m', family='markov', work=r['work'], form=r['split'])
                for r,row in zip(records, answers, strict=True)]
        self.assertEqual(len(rows), 240)
        baseline = coverage(records, tasks, settings, rows, roster)
        self.assertEqual(baseline['failures'], [])
        self.assertEqual(len(baseline['metrics']['cells']), 6)
        self.assertEqual(baseline['metrics']['counts'], {'reference':120, 'target':120})
        for group in baseline['metrics']['cells']:
            self.assertEqual(group['counts'], {'reference':20, 'target':20})
            for form in ('reference','target'):
                self.assertEqual(group['observed'][form]['sources'], 20)
                self.assertEqual(group['difficulty'][form], ['easy','hard'])
        for form in ('reference','target'):
            changed = [dict(r, difficulty='easy') if r['split']==form else r for r in records]
            report = coverage(changed, tasks, settings, rows, roster)
            self.assertCountEqual(report['failures'], ['preset difficulty levels:'+form+':'+digest(c) for c in PILOT_CORE])
        self.assertEqual(baseline['metrics']['subscales']['melody'], {'reference':120, 'target':120})
        split = [dict(r, scale='first' if i < 120 else 'second') for i, r in enumerate(records)]
        self.assertCountEqual(coverage(split, tasks, settings, rows, roster)['failures'],
                              ['subscale quota:first', 'subscale quota:second'])
        for axis, value, expected in (('tradition','raga_tala','task tradition'),
                                      ('voices','four','source and prompt voices'),
                                      ('ability','orchestration','ability evidence'),
                                      ('extent','work','extent evidence'),
                                      ('extent','notes_chords','extent evidence')):
            changed = [dict(r, axes={**r['axes'], axis:value}) for r in records]
            altered = dict(settings, core=[{**c, axis:value} for c in PILOT_CORE])
            report = coverage(changed, tasks, altered, rows, roster)
            self.assertEqual(sum(v.startswith(expected+':') for v in report['failures']), 240)
            self.assertEqual(report['metrics']['counts'], {'reference':0, 'target':0})
            self.assertTrue(all(group['counts'] == {'reference':0, 'target':0} for group in report['metrics']['cells']))
            self.assertTrue(all(not group['observed'][form]['responses'] for group in report['metrics']['cells']
                                for form in ('reference', 'target')))
        altered = dict(records[0], level='L3' if records[0]['level']=='L1' else 'L1')
        self.assertIn('complexity evidence', coverage_provenance(altered, item(altered))[0])
        omitted = rows[:-1]
        report = coverage(records, tasks, settings, omitted, roster)
        self.assertIn('assigned responses:'+rows[-1]['id'], report['missing'])
        missing_cell = [dict(r) for r in records]
        missing_cell[0]['axes'] = dict(cell, task='harmonization')
        self.assertIn('unregistered cell', coverage(missing_cell, tasks, settings, rows, roster)['missing'])

    def test_imported_coverage_requires_applicable_rules_and_measured_extent(self):
        from Services.Benchmark.v3.acceptance import coverage_provenance
        from Services.Benchmark.v3.bank import imported_task
        for level in ('L1', 'L3'):
            original = next(r for r in synthetic(20, 315) if r['split'] == 'reference' and r['level'] == level)
            axes = dict(ability='melody', tradition='western_tonal', task='constrained_generation',
                        extent='bars', voices='solo', level=level)
            source = dict(original, axes=axes, scale='melody', kind=axes['task'])
            pilot = item(source)
            source['specification'] = dict(plan=pilot['input']['plan'], rules=pilot['rules'],
                                           harmony=pilot['harmony'], tradition=axes['tradition'])
            task = imported_task(source)
            issues, absent = coverage_provenance(source, task)
            self.assertEqual(issues, [])
            self.assertEqual(absent, ['ability evidence'] if level == 'L1' else [])
            source['specification']['development'] = True
            task = imported_task(source)
            self.assertEqual(coverage_provenance(source, task), ([], []))
            altered = dict(source, axes=dict(axes, ability='orchestration', extent='work'))
            self.assertEqual(coverage_provenance(altered, task), (['ability evidence'], ['extent evidence']))
            altered = dict(source, axes=dict(axes, extent='notes_chords'))
            self.assertIn('extent evidence', coverage_provenance(altered, task)[0])
            task['input']['plan']['bars'] += 1
            self.assertIn('extent evidence', coverage_provenance(source, task)[0])

    def test_imported_structural_extents(self):
        from Services.Benchmark.v3.acceptance import coverage, coverage_provenance, extent_evidence
        from Services.Benchmark.benchmark import add_composer_rule
        from Services.Benchmark.v3.bank import imported_task
        from Services.Composer.generator_plan import Grammar, Plan
        original = next(r for r in synthetic(20, 315) if r['split'] == 'reference')
        original = dict(original, level='L3')
        voice = original['score']['voices'][0]
        doubled = [dict(pitch=e['pitch'], duration=[2*e['duration'][0], e['duration'][1]]) for e in voice]
        lines = [build_score([doubled])['voices'][0]]
        score = dict(version=1, voices=lines)
        width = sum(e['duration'][0] for e in voice[:4])
        options = dict(key='C major', meter=(width, 4), parts={'lead': (0, 127)})
        axes = dict(ability='melody', tradition='western_tonal', task='constrained_generation',
                    voices='solo', level=original['level'])
        shapes = dict(section={'A': {'a':2, 'b':2}}, form={'A': {'a':2}, 'B': {'b':2}})
        sources, tasks = {}, {}
        for extent, shape in shapes.items():
            plan = Plan.movements(movements={'I':shape}, **options)
            plan = add_composer_rule(plan, 'steps', 'melodic', 'lead', allowed=[-2,-1,0,1,2])
            plan = plan.harmony(['I']*4)
            for i, (section, length) in enumerate(plan.data['sections']):
                self.assertEqual(extent_evidence(plan.data, lines), 'bars')
                pattern = ' '.join(f"X({e['duration'][0]})" for e in lines[0][i*4:(i+1)*4])
                plan = plan.phrase('lead', section, Grammar.bar(length*width, [(1, pattern)]))
            plan = plan.data
            self.assertEqual(extent_evidence(plan, lines), extent)
            specification = dict(plan=plan, rules=['range','steps'], harmony=['I']*4,
                                 tradition=axes['tradition'])
            source = dict(original, score=score, sha256=digest(score), work='work-'+extent,
                          uri='urn:test:'+extent, axes=dict(axes, extent=extent), scale='melody',
                          kind=axes['task'], specification=specification)
            task = imported_task(source)
            sources[extent], tasks[source['id']] = source, task
            self.assertEqual(coverage_provenance(source, task), ([], []))
            incomplete = dict(plan, phrases=plan['phrases'][1:])
            self.assertEqual(extent_evidence(incomplete, lines), 'bars')
            whole = ' '.join(f"X({e['duration'][0]})" for e in lines[0])
            grouped = Plan.restore(incomplete).phrase('lead', 'I', Grammar.bar(4*width, [(1, whole)]))
            self.assertEqual(extent_evidence(grouped.data, lines), 'bars')
            wrong = Plan.restore(plan).phrase('lead', 'I/A/a', Grammar.bar(2*width, [(1, f'X({2*width})')]))
            self.assertEqual(extent_evidence(wrong.data, lines), 'inconsistent')
            broken = deepcopy(plan)
            broken['groups'][0]['end'] += 1
            self.assertEqual(extent_evidence(broken, lines), 'inconsistent')
            self.assertEqual(extent_evidence(plan, [lines[0][:-1]]), 'inconsistent')
        short_plan = Plan.movements(movements={'I':{'A':{'a':1, 'b':1}}}, **options).harmony(['I']*2).data
        short_voice = build_score([voice])['voices']
        self.assertEqual(extent_evidence(short_plan, short_voice), 'bars')
        crossed = deepcopy(lines)
        crossed[0][3]['duration'][0] += crossed[0][4]['duration'][0]
        del crossed[0][4]
        self.assertEqual(extent_evidence(plan, crossed), 'inconsistent')
        base = Plan(sections=[('A', 4)], **options)
        pattern = ' '.join(f"X({e['duration'][0]})" for e in lines[0])
        phrase = base.phrase('lead', 'A', Grammar.bar(4*width, [(1, pattern)]))
        self.assertEqual(extent_evidence(phrase.data, lines), 'phrase')
        work_source = sources['form']
        work_task = tasks[work_source['id']]
        plan = work_task['input']['plan']
        work = dict(work_source, axes=dict(axes, extent='work'), origin='commission',
                    collection='test collection', license='test license', permission='test permission',
                    uri='urn:test:complete-work')
        work_task = imported_task(work)
        registration = dict(work=work['work'], uri=work['uri'], sha256=work['sha256'],
                            plan_sha256=digest(plan), start=0, end=4*width)
        self.assertEqual(coverage_provenance(work, work_task), ([], ['extent evidence']))
        self.assertEqual(coverage_provenance(work, work_task, registration), ([], []))
        for field in registration:
            changed = {**registration, field:1 if field in ('start','end') else 'other'}
            self.assertIn('extent evidence', coverage_provenance(work, work_task, changed)[0])
        generated = dict(work, collection='generated', license='project-generated',
                         permission='generated-in-project')
        generated_task = imported_task(generated)
        self.assertIn('extent evidence', coverage_provenance(generated, generated_task, registration)[0])
        settings = dict(challenge=[work['axes']], complete_works={work['id']:registration})
        report = coverage([work], {work['id']:work_task}, settings, [])
        self.assertEqual(report['metrics']['counts']['reference'], 1)
        settings['complete_works'] = {'other':registration}
        with self.assertRaisesRegex(ValueError, 'complete work'):
            coverage([work], {work['id']:work_task}, settings, [])

    def test_imported_theme_returns(self):
        from Services.Benchmark.v3.acceptance import coverage_provenance, extent_evidence
        from Services.Benchmark.v3.bank import imported_task
        from Services.Composer.generator_plan import Plan
        source, contrast = [r for r in synthetic(10, 315) if r['split'] == 'reference']
        first, middle = (r['score']['voices'][0] for r in (source, contrast))
        events = [dict(pitch=e['pitch'], duration=e['duration']) for e in first + middle + first]
        score = build_score([events])
        width = sum(e['duration'][0] for e in first[:4])
        options = dict(key='C major', meter=(width, 4), parts={'lead': (0, 127)})
        plan = Plan.form(**options, lengths={'A':2, 'B':2}, order=['A', 'B', 'A'], returns=['lead'])
        plan = plan.harmony(['I']*6).data
        axes = dict(ability='melody', tradition='western_tonal', task='constrained_generation',
                    voices='solo', level=source['level'], extent='form')
        specification = dict(plan=plan, rules=['range'], harmony=['I']*6, development=True,
                             tradition=axes['tradition'])
        record = dict(source, score=score, sha256=digest(score), axes=axes, scale='melody',
                      kind=axes['task'], specification=specification)
        self.assertEqual(coverage_provenance(record, imported_task(record)), ([], []))
        lines = score['voices']
        self.assertEqual(extent_evidence(dict(plan, shares=[]), lines), 'bars')
        link = plan['shares'][0]
        for change in (dict(fields=['rhythm']), dict(fields=['pitch']), dict(target='A')):
            self.assertEqual(extent_evidence(dict(plan, shares=[dict(link, **change)]), lines), 'bars')
        for change in (dict(transpose=1), dict(target='other'), dict(target_part='other')):
            self.assertEqual(extent_evidence(dict(plan, shares=[dict(link, **change)]), lines), 'inconsistent')
        for alteration in ('pitch', 'rest', 'duration'):
            changed = deepcopy(lines)
            event = changed[0][-1]
            if alteration == 'pitch':
                event['pitch']['octave'] += 1
            elif alteration == 'rest':
                event['pitch'] = None
            else:
                other = next(e for e in changed[0][-4:] if e['duration'] != event['duration'])
                event['duration'], other['duration'] = other['duration'], event['duration']
            self.assertEqual(extent_evidence(plan, changed), 'inconsistent')
        short = Plan.form(**options, lengths={'A':1}, order=['A', 'A'], returns=['lead'])
        self.assertEqual(extent_evidence(short.data, build_score([events[:4]*2])['voices']), 'bars')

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
