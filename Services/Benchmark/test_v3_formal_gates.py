import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import digest, make_task, task_request
from Services.Benchmark.v3.acceptance import (coverage_provenance, diagnosis, discrimination, permission_issues,
                                               preset_difficulty, representativeness, retest)
from Services.Benchmark.v3.bank import edit_windows, source_graph
from Services.Benchmark.v3.controls import transformation_coverage, voice_permutation
from Services.Benchmark.v3.fairness import fairness
from Services.Benchmark.v3.pilot import BUDGET
from Services.Benchmark.v3.private import check_response
from Services.Benchmark.v3.reproduce import begin_execution, finish_snapshot, snapshot_protocol, snapshot_provenance
from Services.Benchmark.v3.rule_evidence import check_case, missing_criterion
from Services.Composer.generator_plan import Plan


def rests(*lengths):
    return dict(version=1, voices=[[dict(id=str(i), pitch=None, duration=[n, 1]) for i, n in enumerate(lengths)]])


def source(name, split, score):
    return dict(id=name, work=name, parent=name, adaptations=[], uri='urn:test:'+name, split=split, score=score,
                sha256=digest(score), collection='test', license='test', permission='test terms', origin='score',
                training=False, evaluation=True, redistribute=False, kind='constrained_generation', level='L1')


class FormalGatesTest(unittest.TestCase):
    def setUp(self):
        plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'a': (0, 127)})
        task = make_task('a', 'constrained_generation', plan, source_group='a', split='dev',
                         rules=['range'], harmony=['I'], version=3)
        task.update(split='target', source_split='target', budget=BUDGET)
        task['input']['development'] = True
        self.task = task
        self.request = task_request(task, BUDGET)

    def row(self, score, status):
        response = dict(status=status, score=score, request=digest(self.request), tokens=0, cpu_ns=0, elapsed_ns=1, cost=0)
        return dict(id='a', lineage='m', family='f', work='a', form='target', response=response,
                    audit=check_response(self.task, response))

    def test_d1_missing_requires_actual_field_and_parser_location(self):
        case = dict(kind='missing', field='pitch', path='voices[0][0].pitch')
        score = rests(4)
        del score['voices'][0][0]['pitch']
        self.assertTrue(check_case(self.task, 'range', case, score)['matched'])
        self.assertFalse(check_case(self.task, 'range', dict(case, path='voices[0][1].pitch'), score)['matched'])
        for rule in ('range', 'steps'):
            task = dict(self.task, rules=[rule])
            self.assertTrue(check_case(task, rule, dict(kind='missing'), score)['matched'])
            for field in ('id', 'duration'):
                wrong = rests(4)
                del wrong['voices'][0][0][field]
                self.assertFalse(check_case(task, rule, dict(kind='missing'), wrong)['matched'])
        invalid = rests(4)
        invalid['voices'][0][0]['id'] = ''
        for value in (None, {}, invalid, dict(score, version=2), dict(score, fake=True)):
            self.assertFalse(check_case(self.task, 'range', case, value)['matched'])

    def test_d1_uncheckable_requires_same_rule_and_specific_reason(self):
        case = dict(reason='pitch spelling lost in projection')
        item = dict(rule_id='spelling', layer='uncheckable', valid=None, applicable=False, coverage=0, **case)
        self.assertTrue(missing_criterion('spelling', case, item))
        self.assertFalse(missing_criterion('other', case, item))
        self.assertFalse(missing_criterion('spelling', dict(reason='other reason'), item))
        for reason in ('', None, 'uncheckable', 'unknown'):
            self.assertFalse(missing_criterion('spelling', dict(reason=reason), dict(item, reason=reason)))

    def test_d2_identical_outcomes_need_independent_calls(self):
        seeds = [list(range(5)), list(range(5, 10))]
        model = dict(lineage='m', deterministic=False, retest_seeds=seeds, assigned=['a', 'b'])
        tasks = {'a':self.task, 'b':dict(self.task, task_id='b', source_group='b')}
        rows, prompts = [], []
        for name, task in tasks.items():
            prompt = task_request(task, BUDGET)
            response = dict(status='refused', score=None, request=digest(prompt), elapsed_ns=1, cpu_ns=0, tokens=0, cost=0)
            rows.append(dict(id=name, lineage='m', work=name, form='target', family='f', response=response,
                             audit=check_response(task, response)))
            prompts.append(prompt)
        submission = dict(model=digest(model), responses=[row['response'] for row in rows])
        rounds = []
        for r, group in enumerate(seeds, 1):
            draws = []
            for i, seed in enumerate(group, 1):
                calls = []
                for j, (row, prompt) in enumerate(zip(rows, prompts, strict=True)):
                    actual = seed*len(prompts)+j
                    receipt = dict(call_id=f'unit-{r}-{i}-{j}', lineage='m', model=digest(model), id=row['id'],
                                   round=r, draw=i, seed=actual, request=digest(dict(prompt, sample_seed=actual)),
                                   response=digest(row['response']))
                    calls.append(dict(receipt, binding=digest(receipt)))
                draws.append(dict(seed=seed, submission=submission, calls=calls))
            rounds.append(draws)

        def run(data):
            return retest(model, rows, dict(rounds=data), tasks)

        summary, pairs, errors = run(rounds)
        self.assertFalse(summary['incomplete'])
        self.assertEqual(summary['verified_calls'], 20)
        self.assertEqual(summary['mean_within_task_variance'], 0.)
        self.assertEqual((len(pairs), errors), (2, []))
        batch_seed = deepcopy(rounds)
        call = batch_seed[0][0]['calls'][1]
        call.update(seed=0, request=digest(dict(prompts[1], sample_seed=0)))
        call['binding'] = digest({k:v for k,v in call.items() if k != 'binding'})
        self.assertTrue(run(batch_seed)[2])
        partial = deepcopy(rounds)
        del partial[1][0]['calls']
        self.assertEqual(run(partial)[1:], ([], []))
        self.assertTrue(run(partial)[0]['incomplete'])
        for field in ('lineage', 'model', 'round', 'draw', 'id', 'seed', 'request', 'response', 'call_id'):
            changed = deepcopy(rounds)
            call = changed[1][4]['calls'][0]
            call[field] = 'unit-1-1-0' if field == 'call_id' else 'changed'
            call['binding'] = digest({k:v for k,v in call.items() if k != 'binding'})
            self.assertTrue(run(changed)[2], field)
        swapped = deepcopy(rounds)
        swapped[0][0]['calls'], swapped[1][0]['calls'] = swapped[1][0]['calls'], swapped[0][0]['calls']
        self.assertTrue(run(swapped)[2])

    def test_d2_deterministic_copy_is_not_a_second_execution(self):
        model = dict(lineage='m', deterministic=True, assigned=['a'])
        row = self.row(None, 'refused')
        submission = dict(model=digest(model), responses=[row['response']])
        def run(data):
            return retest(model, [row], data, {'a':self.task})
        summary, pairs, errors = run(submission)
        self.assertEqual((summary['identical'], pairs, errors), (1, [], []))
        self.assertTrue(summary['incomplete'])
        receipts = []
        for i in (1, 2):
            receipt = dict(call_id='unit-'+str(i), model=digest(model), lineage='m', id='a', round=i, draw=1,
                           request=digest(self.request), response=digest(row['response']))
            receipts.append(dict(receipt, binding=digest(receipt)))
        evidence = dict(submission=submission, initial_calls=receipts[:1], calls=receipts[1:])
        summary, pairs, errors = run(evidence)
        self.assertTrue(summary['calls_complete'])
        self.assertEqual((summary['verified_calls'], len(pairs), errors), (2, 1, []))
        self.assertTrue(run(dict(evidence, calls=evidence['initial_calls']))[2])
        changed = deepcopy(evidence)
        changed['submission']['responses'][0]['elapsed_ns'] += 1
        self.assertTrue(run(changed)[2])

    def test_d3_link_prerequisites_preserve_failures(self):
        passed, failed, missing = (dict(status=s) for s in ('通过', '未通过', '证据不足'))
        for fit, anchors in ((missing, missing), (failed, missing), (passed, missing)):
            checks = dict(estimable=fit, anchors=anchors, recovery=failed)
            result = discrimination(checks)
            self.assertEqual(result['status'], '证据不足')
            self.assertEqual(result['metrics'], checks)
            self.assertIn('recovery', result['failures'])
        self.assertEqual(discrimination(dict(estimable=passed, anchors=failed))['status'], '未通过')
        self.assertEqual(discrimination(dict(estimable=passed, anchors=passed, prediction=failed))['status'], '未通过')

    def test_d4_difficulty_is_not_complexity(self):
        record = source('a', 'target', rests(4))
        record.update(axes=dict(level='L1'), specification=dict(level='L1', difficulty='easy'))
        self.assertEqual(preset_difficulty(record), 'easy')
        issues, _ = coverage_provenance(record, self.task)
        self.assertNotIn('complexity evidence', issues)
        self.assertNotIn('preset difficulty evidence', issues)
        self.assertIn('preset difficulty evidence', coverage_provenance(dict(record, difficulty='hard'), self.task)[0])
        record['specification']['level'] = 'L2'
        self.assertIn('complexity evidence', coverage_provenance(record, self.task)[0])

    def test_d5_rights_and_empty_frame(self):
        record = source('a', 'target', rests(4))
        record['permission_evidence'] = {}
        for scope in ('training', 'evaluation'):
            claim = dict(work='a', uri='urn:test:terms', scope=scope, allowed=record[scope],
                         statement='Test: training prohibited, evaluation permitted')
            record['permission_evidence'][scope] = dict(claim, sha256=digest(claim))
        self.assertEqual(list(permission_issues(record)), [])
        self.assertIn('training', permission_issues(dict(record, training=None)))
        record['permission_evidence']['training'] = record['permission_evidence']['evaluation']
        self.assertIn('training', permission_issues(record))
        self.assertEqual(representativeness([record], {}, {}, [])['metrics']['real'], 0)
        settings = dict(frame=dict(task={'local_edit':1}, voices={'solo':1}, extent={'bars':1}))
        result = representativeness([], settings, {}, [])
        self.assertEqual(result['status'], '证据不足')
        self.assertEqual(result['metrics']['tv'], {})

    def test_d6_dif_failure_distinct_from_missing(self):
        def assess(dif):
            return fairness([], {}, [], {}, {}, dif)
        self.assertIn('independent DIF checks', assess(dict(status='未通过'))['failures'])
        for dif in (None, {}, dict(status='证据不足')):
            self.assertIn('independent DIF checks', assess(dif)['missing'])

    def test_d7_transformations_are_task_and_rule_specific(self):
        tasks = dict(a=dict(self.task, split='dev'), b=dict(self.task, split='dev', rules=['range', 'steps']))
        observed = {('a', 'range', k) for k in ('transpose', 'duration', 'ids', 'roundtrip')}
        gaps = transformation_coverage(tasks, observed)
        self.assertIn('transformation:voices', gaps)
        self.assertIn('transformation:id:b:0:range:duration', gaps)
        self.assertIn('transformation:id:b:0:steps:transpose', gaps)
        with self.assertRaisesRegex(ValueError, 'voice permutation'):
            voice_permutation(self.task, dict(legal=rests(4), changed=rests(4), permutation=[0]))

    def test_d8_work_aliases_and_edit_window(self):
        a, b = source('a', 'dev', rests(1, 1, 1, 1)), source('b', 'target', rests(1, 1, 1, 2))
        graph = source_graph([a,b])
        self.assertEqual(len(graph['components']), 2)
        self.assertEqual(graph['comparisons'], 14)
        for left, right in ((a, dict(b, parent='a')), (dict(a, parent='x'), dict(b, adaptations=['x']))):
            with self.assertRaisesRegex(ValueError, 'component'):
                source_graph([left, right])
        for r in (a, b):
            r.update(kind='local_edit', specification=dict(window=dict(start=0, end=1)))
        self.assertEqual(source_graph([a, dict(b, split='dev')])['comparisons'], graph['comparisons'])
        with self.assertRaisesRegex(ValueError, 'edit_window'):
            source_graph([a,b])

    def test_d8_short_edit_windows_share_context_across_schemas(self):
        implicit = dict(source('a', 'dev', rests(1, 1, 1, 1, 1, 1, 1, 1)), kind='local_edit')
        explicit = dict(source('b', 'target', rests(3, 1, 1, 1, 1, 1, 1, 2)), kind='local_edit',
                        specification=dict(window=dict(start=5, end=7)))
        self.assertEqual(list(edit_windows(implicit)), list(edit_windows(explicit)))
        different = dict(explicit, score=rests(3, 1, 1, 1, 1, 2, 1, 2))
        self.assertNotEqual(list(edit_windows(implicit)), list(edit_windows(different)))

    def test_d9_receipt_binds_environment_and_operator(self):
        fields = dict(binding=digest('unit'), report={})
        a = finish_snapshot(fields, 'auditor', 'one', begin_execution())
        self.assertEqual(snapshot_provenance(a), 'verified')
        import os
        if hasattr(os, 'getuid'):
            import pwd
            from Services.Benchmark.v3.human import identity_key
            self.assertEqual(a['execution']['account'], digest(identity_key(pwd.getpwuid(os.getuid()).pw_name)))
        b = dict(a, operator='other', environment='two')
        self.assertEqual(snapshot_provenance(b), 'mismatch')
        self.assertEqual(snapshot_protocol([a,b]), (False, 1e-6))
        for key in a['runtime']:
            damaged = deepcopy(a)
            del damaged['runtime'][key]
            self.assertEqual(snapshot_provenance(damaged), 'missing')
        second = finish_snapshot(fields, 'other', 'two', begin_execution())
        self.assertFalse(snapshot_protocol([a, second])[0])

    def test_d10_trace_requires_recomputed_diagnostics(self):
        rows = [self.row(None, 'refused'), self.row({}, 'returned'), self.row(rests(4), 'returned')]
        def traces(sample):
            return diagnosis(sample, None, [], [], [], tasks={'a':self.task})['metrics']['traced']
        self.assertEqual(traces(rows), 3)
        scopes = {d['scope'] for row in rows for d in row['audit']['diagnostics']}
        self.assertEqual(scopes, {'format', 'event', 'score', 'call'})
        for row in rows:
            for index, diagnostic in enumerate(row['audit']['diagnostics']):
                changed = deepcopy(row)
                fake = changed['audit']['diagnostics'][index]
                if diagnostic['scope'] == 'event':
                    fake['locations'][0]['bar'] += 1
                elif diagnostic['scope'] == 'format':
                    fake['path'] = 'voices[9]'
                else:
                    fake['actual'] = 'failure'
                self.assertEqual(traces([changed]), 0)
        self.assertEqual(traces([dict(rows[0], audit=dict(success=0, reason='refused'))]), 0)
