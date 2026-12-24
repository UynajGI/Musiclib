import json
import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import TASK_TYPES as LEGACY_TASKS, add_composer_rule, digest
from Services.Benchmark.v3.registry import AXES
from Services.Benchmark.v3.task_protocol import (MissingEvidence, TASK_TYPES, adapter_request, check_task,
                                                 compile_task, evaluate, witness_response)
from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan


def exercise(kind, voices, **conditions):
    score = build_score(voices)
    plan = Plan(key='C major', meter=(len(voices[0]), 4), sections=[('A', 1)],
                parts={f'p{i}':(48, 72) for i in range(len(voices))})
    return dict(id='private-work', work='private-original', uri='private-location', split='target',
                evaluation=True, kind=kind, level='L2', difficulty='regular', score=score, sha256=digest(score),
                specification=dict(plan=plan.data, rules=['range'], harmony=['I'], tradition='western_tonal',
                                   **conditions))


def cases():
    for kind in ('free_generation', 'constrained_generation', 'melodization'):
        record = exercise(kind, [[60]])
        yield record, record['score'], build_score([[61 if kind == 'melodization' else 73]])
    for kind in ('continuation', 'local_edit', 'infill'):
        record = exercise(kind, [[60]*3, [64]*3])
        parent = deepcopy(record['score'])
        for line in parent['voices']:
            if kind == 'continuation':
                del line[1:]
            else:
                line[1]['pitch'] = None
                record['specification']['window'] = dict(start=1, end=2)
        record['specification']['input_score'] = parent
        bad = deepcopy(record['score'])
        bad['voices'][1][0]['pitch']['alter'] = 1
        yield record, record['score'], bad
    for kind in ('harmonization', 'voice_completion'):
        record = exercise(kind, [[60], [64], [67], [72]])
        count = 1 if kind == 'harmonization' else 3
        fixed = deepcopy(record['score']['voices'][:count])
        record['specification'].update(fixed_parts=[f'p{i}' for i in range(count)],
                                       input_score=dict(version=1, voices=fixed))
        yield record, record['score'], build_score([[72], [64], [67], [72]])
    for kind in ('variation', 'style_transfer'):
        source = build_score([[60, 63]])
        record = exercise(kind, [[60, 64]], input_score=source)
        if kind == 'style_transfer':
            record['specification']['target_pitch_classes'] = [0, 4, 7]
        yield record, record['score'], source
    source = build_score([[60], [67]])
    record = exercise('orchestration', [[60], [67]], input_score=source,
                      instrument_ranges={'violin':[55, 100], 'flute':[62, 96]})
    record['instruments'] = dict(p0='violin', p1='flute')
    yield record, dict(score=source, instruments=record['instruments']), dict(
        score=source, instruments=dict(p0='flute', p1='violin'))
    for kind in ('error_detection', 'error_repair'):
        source = build_score([[60], [dict(letter='F', alter=-1, octave=4)]])
        record = exercise(kind, [[60], [64]], input_score=source, intervals=[[2, 4]])
        if kind == 'error_repair':
            record['specification'].update(locks=['input-v0-e0'], window=dict(start=0, end=1))
            yield record, record['score'], source
        else:
            ids = ['input-v0-e0', 'input-v1-e0']
            yield record, dict(errors=[dict(category='spelled_interval', event_ids=ids)]), dict(errors=[])


def case(kind):
    return next(row for row in cases() if row[0]['kind'] == kind)


class TaskProtocolTest(unittest.TestCase):
    def test_public_roundtrip_and_hard_checks(self):
        seen = set()
        for record, answer, wrong in cases():
            kind = record['kind']
            seen.add(kind)
            with self.subTest(kind=kind):
                before = digest(record)
                task = compile_task(record)
                self.assertEqual(before, digest(record))
                self.assertEqual(kind, task['task_type'])
                encoded = json.dumps(adapter_request(task))
                for private in ['private-', record['sha256'], 'source_group', 'witness']:
                    self.assertNotIn(private, encoded)
                task = json.loads(encoded)
                self.assertTrue(check_task(task))
                result = evaluate(task, answer)
                self.assertEqual(result['success'], 1, result['diagnostics'])
                self.assertTrue(result['program'])
                self.assertTrue(all(row['valid'] is True for row in result['program']))
                rejected = evaluate(task, wrong)
                self.assertEqual(rejected['success'], 0)
                self.assertTrue(rejected['diagnostics'])
                self.assertTrue(any(item['locations'] for item in rejected['diagnostics']))
                self.assertEqual(evaluate(task, {})['status'], 'parse_error')
                with self.assertRaises(MissingEvidence):
                    compile_task(dict(record, specification=dict(record['specification'], tradition='maqam')))
                with self.assertRaises(ValueError):
                    adapter_request(dict(task, reference=answer))
        self.assertEqual(seen, set(AXES['task']))
        self.assertEqual(TASK_TYPES, seen)
        self.assertEqual(LEGACY_TASKS, {'continuation', 'constrained_generation', 'local_edit'})

    def test_special_witness_response_schemas(self):
        for kind in ('error_detection', 'orchestration'):
            record, _, _ = case(kind)
            task = compile_task(record)
            original = deepcopy(record)
            response = witness_response(record, task)
            self.assertEqual(record, original)
            self.assertEqual(evaluate(task, response)['success'], 1)
            if kind == 'error_detection':
                self.assertEqual(set(response), {'errors'})
                self.assertTrue(response['errors'])
            else:
                self.assertEqual(set(response), {'score', 'instruments'})
                self.assertEqual(response['instruments'], record['instruments'])
        record, answer, _ = case('constrained_generation')
        task = compile_task(record)
        self.assertEqual(witness_response(record, task), answer)

    def test_detection_legal_reference_and_input_errors_are_independent(self):
        record, answer, _ = case('error_detection')
        original = deepcopy(record)
        task = compile_task(record)
        self.assertEqual(witness_response(record, task), answer)
        self.assertEqual(record, original)
        self.assertNotEqual(record['score'], record['specification']['input_score'])
        illegal = deepcopy(record)
        illegal['score'] = deepcopy(record['specification']['input_score'])
        illegal['sha256'] = digest(illegal['score'])
        with self.assertRaisesRegex(ValueError, 'invalid private legal reference'):
            compile_task(illegal)
        with self.assertRaisesRegex(ValueError, 'invalid private legal reference'):
            witness_response(illegal, task)
        no_error = deepcopy(record)
        no_error['specification']['input_score'] = deepcopy(record['score'])
        with self.assertRaisesRegex(MissingEvidence, 'no demonstrable input error'):
            compile_task(no_error)
        shifted = deepcopy(record)
        shifted['specification']['input_score']['voices'][1][0]['pitch']['alter'] = 0
        with self.assertRaisesRegex(ValueError, 'private record does not match'):
            witness_response(shifted, task)

    def test_spelling_detection_exact_pairs(self):
        record, answer, _ = case('error_detection')
        task = compile_task(record)
        issue = answer['errors'][0]
        for wrong in [dict(issue, category='range'), dict(issue, event_ids=['input-v1-e0'])]:
            result = evaluate(task, dict(errors=[wrong]))
            self.assertEqual(result['success'], 0)
            self.assertEqual(result['diagnostics'][0]['locations'][0]['source'], 'input')
        self.assertEqual(evaluate(task, dict(errors=[issue, issue]))['status'], 'parse_error')
        self.assertEqual(evaluate(task, record['score'])['status'], 'parse_error')
        record['specification']['input_score'] = record['score']
        with self.assertRaises(MissingEvidence):
            compile_task(record)

    def test_repair_regression_and_locks(self):
        record, answer, wrong = case('error_repair')
        task = compile_task(record)
        self.assertTrue(evaluate(task, wrong)['repair']['remaining'])
        self.assertTrue(evaluate(task, answer)['repair']['resolved'])
        regression = evaluate(task, build_score([[72], [76]]))
        self.assertEqual(regression['success'], 0)
        self.assertTrue(regression['repair']['resolved'])
        self.assertIn('range', {row['category'] for row in regression['repair']['introduced']})
        self.assertIn('locked_event_modified', {row['rule'] for row in regression['diagnostics']})
        self.assertFalse(evaluate(task, build_score([[60], [None]]))['success'])

    def test_private_feasibility_and_projection(self):
        record, answer, _ = case('continuation')
        task = compile_task(record)
        self.assertEqual(len(task['locked_event_ids']), 2)
        request = adapter_request(task)
        request['input']['score']['voices'][0][0]['pitch'] = None
        self.assertTrue(check_task(task))
        with self.assertRaises(ValueError):
            check_task(request)
        for override in [dict(evaluation=False), dict(sha256='0'*64), dict(difficulty='L3')]:
            with self.assertRaises(ValueError):
                compile_task(dict(record, **override))
        for field, value in [('lines', {'p0': answer['voices'][0]}), ('answer', answer), ('edit', {'score':answer})]:
            altered = deepcopy(record)
            altered['specification']['plan'][field] = value
            with self.assertRaises(ValueError):
                compile_task(altered)
        bad = deepcopy(answer)
        bad['voices'][0][0]['pitch'] = None
        with self.assertRaises(ValueError):
            compile_task(dict(record, score=bad, sha256=digest(bad)))

    def test_formal_rule_recomputed_and_not_applicable(self):
        record, _, _ = case('constrained_generation')
        spec = record['specification']
        spec['rules'].append('diatonic')
        plan = Plan.restore(spec['plan'])
        spec['plan'] = add_composer_rule(plan, 'diatonic', 'pitch', 'p0', allowed=[0, 2, 4], modulo_octave=True).data
        result = evaluate(compile_task(record), build_score([[61]]))
        self.assertEqual(result['diagnostics'][0]['rule'], 'diatonic')
        self.assertEqual(result['diagnostics'][0]['locations'][0]['event'], 'input-v0-e0')
        spec['plan'] = add_composer_rule(plan, 'diatonic', 'melodic', 'p0', allowed=[1, 2]).data
        with self.assertRaises(MissingEvidence):
            compile_task(record)

    def test_mask_and_fixed_parts(self):
        record, answer, _ = case('infill')
        task = compile_task(record)
        self.assertFalse(evaluate(task, task['input']['score'])['success'])
        record['specification']['input_score'] = answer
        with self.assertRaises(ValueError):
            compile_task(record)
        record, answer, _ = case('harmonization')
        self.assertFalse(evaluate(compile_task(record), build_score([[60], [64], [66], [72]]))['success'])
        record['specification']['input_score'] = answer
        with self.assertRaises(ValueError):
            compile_task(record)

    def test_separate_subjective_evidence(self):
        record, answer, _ = case('free_generation')
        result = evaluate(compile_task(record), answer)
        self.assertEqual(result['dimensions']['legality'], 1)
        self.assertEqual(set(result['missing_evidence']), {'style_annotation', 'blind_listening', 'distribution'})
        self.assertTrue(all(result['dimensions'][k] is None for k in result['missing_evidence']))
