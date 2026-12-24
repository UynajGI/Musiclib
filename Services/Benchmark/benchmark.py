"""Versioned task, scoring, dataset and training primitives for Musiclib Benchmark."""

from __future__ import annotations

import copy
import hashlib
import json
import random
import subprocess
import time
import uuid
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]

from Services.Composer.composer import _midi_pitch, build_score, validate_score, score_events
from Services.Composer.generator_check import verify_plan
from Services.Composer.generator_harmony import track
from Services.Composer.generator_proof import generator_certificate, audit_generator
from Services.Composer.generator_plan import Plan
from Services.Composer.generator_rules import music_rule
from Services.IO import score_io

SCHEMA = 'musiclib.benchmark'
VERSION = 1
SPLITS = {'train', 'dev', 'test'}
TASK_TYPES = {'constrained_generation', 'continuation', 'local_edit'}


class BenchmarkError(ValueError):
    """Invalid benchmark data or execution state."""


def canonical(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()


def digest(value: Any) -> str:
    return hashlib.sha256(canonical(value)).hexdigest()


def _required(obj: dict, keys: Iterable[str], label: str) -> None:
    missing = sorted(set(keys) - obj.keys())
    if missing:
        raise BenchmarkError(f'{label} missing fields: {missing}')


def make_task(task_id: str, task_type: str, plan: dict, *, source_group: str,
              split: str, rules: list[str], input_score: dict | None = None,
              target: dict | None = None, locked_event_ids: list[str] | None = None,
              writable_window: dict | None = None, domain: str = 'western_tonal',
              harmony: list[str] | None = None, seed: int = 0,
              license_id: str = 'project-generated', training_allowed: bool = False,
              redistribution_allowed: bool = False, source_uri: str | None = None,
              content_sha256: str | None = None, lean_audit: dict | None = None,
              version: int = 1) -> dict:
    if task_type not in TASK_TYPES or split not in SPLITS:
        raise BenchmarkError('unsupported task type or split')
    if type(training_allowed) is not bool or type(redistribution_allowed) is not bool:
        raise BenchmarkError('training and redistribution rights must be booleans')
    plan_value = plan.data if isinstance(plan, Plan) else copy.deepcopy(plan)
    task = {
        'schema': f'{SCHEMA}.task', 'version': version, 'task_id': task_id,
        'task_type': task_type, 'source_group': source_group, 'split': split,
        'domain': domain, 'input': {'plan': plan_value, 'score': copy.deepcopy(input_score)},
        'target': copy.deepcopy(target), 'rules': list(rules),
        'harmony': copy.deepcopy(harmony),
        'locked_event_ids': list(locked_event_ids or []),
        'writable_window': copy.deepcopy(writable_window), 'seed': seed,
        'license_id': license_id,
        'rights': {'training_allowed': training_allowed,
                   'redistribution_allowed': redistribution_allowed,
                   'source_uri': source_uri, 'content_sha256': content_sha256},
        'lean_audit': copy.deepcopy(lean_audit),
    }
    if split == 'test':
        if target is not None:
            raise BenchmarkError('store test answers outside task inputs')
        del task['target']
        _test_inputs([task])
    _required(task, ('task_id', 'source_group', 'input', 'rules', 'seed'), 'task')
    return task


def add_composer_rule(plan: Plan, rule_id: str, kind: str, *parts: str,
                      allowed: list | None = None, modulo_octave: bool = False,
                      section: str | None = None, weight: list[int] | int | None = None) -> Plan:
    """Attach a Composer formal rule through its canonical music_rule constructor."""
    rule = music_rule(rule_id, kind, *parts, allowed=allowed,
                      modulo_octave=modulo_octave, section=section, weight=weight)
    return plan.prefer(rule, weight) if weight is not None else plan.require(rule)


@dataclass
class ScoreResult:
    task_id: str
    parseable: bool
    complete: bool
    status: str
    reward: float
    rule_results: list[dict]
    soft_cost: float
    soft_terms: list[dict]
    coverage: dict
    projection: dict
    counterexamples: list[dict]
    certificate: dict | None
    audit: dict | None
    score_hash: str | None

    def to_dict(self) -> dict:
        return asdict(self)


def _load_score(candidate: Any, input_format: str) -> tuple[dict, dict]:
    if isinstance(candidate, dict):
        score = copy.deepcopy(candidate)
        loss = {'source_format': input_format, 'lost_fields': [], 'notes': []}
    elif isinstance(candidate, (str, Path)):
        path = Path(candidate)
        if input_format == 'json':
            score = json.loads(path.read_text(encoding='utf-8'))
            loss = {'source_format': input_format, 'lost_fields': [], 'notes': []}
        else:
            parsed = score_io.FORMATS[input_format].read(path.read_bytes())
            if input_format == 'midi':
                score, loss = _midi_projection(parsed)
            else:
                score = parsed
                loss = {'source_format': input_format, 'lost_fields': [], 'notes': []}
    else:
        raise BenchmarkError('candidate must be ScoreData or an input file path')
    if input_format == 'json' and isinstance(score, dict) and 'score' in score:
        score = score['score']
    return _normalize_score(score), loss


def _normalize_score(score):
    validate_score(score)
    seen = {e['id'] for voice in score['voices'] for e in voice if 'id' in e}
    for vi, voice in enumerate(score['voices']):
        for ei, event in enumerate(voice):
            if 'pitch' not in event:
                raise BenchmarkError('ScoreData event is missing pitch')
            if 'id' not in event:
                eid = f'input-v{vi}-e{ei}'
                while eid in seen:
                    eid += '-'
                event['id'] = eid
                seen.add(eid)
    score_events(score)
    return score


def _midi_projection(raw: dict) -> tuple[dict, dict]:
    if raw.get('ppqn') != 480:
        raise BenchmarkError('MIDI projection requires PPQN 480')
    notes = raw.get('notes', [])
    tracks = raw.get('tracks') or [{'track': index, 'channel': None,
                                   'end_tick': max((n['end'] for n in notes if n.get('track', 0) == index), default=0)}
                                  for index in sorted({n.get('track', 0) for n in notes})]
    if not tracks:
        raise BenchmarkError('MIDI contains no recoverable voice tracks')
    by_track: dict[int, list[dict]] = defaultdict(list)
    for note in notes:
        by_track[note.get('track', 0)].append(note)
    voices, track_map = [], []
    names = [('C', 0), ('C', 1), ('D', 0), ('E', -1), ('E', 0), ('F', 0),
             ('F', 1), ('G', 0), ('A', -1), ('A', 0), ('B', -1), ('B', 0)]
    for track_info in tracks:
        track_index = track_info['track']
        events, cursor = [], 0
        for note in sorted(by_track[track_index], key=lambda x: (x['start'], x['end'])):
            if note['start'] < cursor:
                raise BenchmarkError(f'polyphonic or overlapping MIDI track {track_index} cannot be projected to one voice')
            if note['start'] > cursor:
                events.append({'pitch': None, 'duration': [note['start'] - cursor, 480]})
            letter, alter = names[note['key'] % 12]
            pitch = {'letter': letter, 'alter': alter, 'octave': note['key'] // 12 - 1}
            events.append({'pitch': pitch, 'duration': [note['end'] - note['start'], 480]})
            cursor = note['end']
        end_tick = track_info['end_tick']
        if end_tick > cursor:
            events.append({'pitch': None, 'duration': [end_tick - cursor, 480]})
        if events:
            voices.append(events)
            track_map.append({'voice': len(voices) - 1, 'track': track_index, 'channel': track_info['channel']})
    if not voices:
        raise BenchmarkError('MIDI tracks contain no positive-duration event')
    return build_score(voices), {'source_format': 'midi', 'ppqn': 480, 'track_map': track_map,
                                 'lost_fields': ['pitch_spelling', 'voice_names', 'harmony', 'sections'],
                                 'notes': ['Track and channel identity, rests, exact tick durations and track end times are preserved; pitch spelling, chord labels and section structure are absent from MIDI.']}


def audit_candidate(task: dict, candidate: Any, *, input_format: str = 'json') -> ScoreResult:
    """Score train/dev tasks; hidden test scoring is restricted to the frozen executor."""
    if task.get('split') not in ('train', 'dev'):
        raise BenchmarkError('direct scoring requires a train or dev task')
    if task['split'] == 'dev' and (task.get('target') is not None or _contains_answer_key(task.get('input'))):
        raise BenchmarkError('dev answers must be withheld from ordinary task records')
    return _audit_candidate_impl(task, candidate, input_format=input_format)


def _audit_candidate_impl(task: dict, candidate: Any, *, input_format: str = 'json') -> ScoreResult:
    """Recompute a final candidate against the task's declared Composer checks."""
    _required(task, ('task_id', 'task_type', 'rules', 'input'), 'task')
    plan, parent = _task_context(task)
    if input_format != 'json' and input_format not in score_io.FORMATS:
        raise BenchmarkError(f'unknown input format: {input_format}')
    try:
        score, projection = _load_score(candidate, input_format)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, UnicodeError) as error:
        return ScoreResult(task['task_id'], False, False, 'parse_error', 0.0, [], 0.0, [],
                           {'declared': len(task['rules']), 'checked': 0, 'uncheckable': list(task['rules'])},
                           {'source_format': input_format, 'lost_fields': [], 'error': str(error)},
                           [], None, None, None)
    data = plan.data
    if len(score['voices']) != len(data['names']):
        return ScoreResult(task['task_id'], True, False, 'task_mismatch', 0.0, [], 0.0, [],
                           {'declared': len(task['rules']), 'checked': 0, 'uncheckable': list(task['rules'])},
                           projection, [{'kind': 'task_mismatch', 'expected_voices': len(data['names']),
                                         'actual_voices': len(score['voices'])}], None, None, digest(score))
    missing_spelling = 'pitch_spelling' in projection.get('lost_fields', [])
    unavailable_rules = {r['id'] for r in data['rules'] if missing_spelling and
                         (r.get('kind') == 'leap-recovery' or r['id'] == 'parallel-perfect')}
    if missing_spelling and data.get('chorale'):
        unavailable_rules.update({'spelling', 'resolution', 'chorale', 'satb'})
    try:
        report = verify_plan(plan, score, task['harmony'])
        certificate = generator_certificate(plan, score, task['harmony'])
        if missing_spelling:
            certificate['status'] = 'projection_only'
            certificate['projection'] = {'source_format': 'midi', 'lost_fields': projection['lost_fields']}
        audit_config = task.get('lean_audit')
        if missing_spelling:
            audit = {'status': 'projection_only', 'program': certificate['program'],
                     'scope': certificate['scope'], 'source_sha256': certificate['source_sha256'],
                     'lost_fields': projection['lost_fields']}
        elif isinstance(audit_config, dict) and {'target', 'lean_root'} <= audit_config.keys():
            audit = audit_generator(plan, score, task['harmony'], audit_config['target'], audit_config['lean_root'])
        else:
            audit = {'status': 'pending_external_kernel_audit', 'program': certificate['program'],
                     'scope': certificate['scope'], 'source_sha256': certificate['source_sha256']}
    except Exception as error:
        raise BenchmarkError(f"checker error for {task['task_id']}: {error}") from error
    counterexamples = [v for v in report['violations'] if v.get('rule', v['kind']) not in unavailable_rules]
    rule_results = [_rule_result(rule, data, report, unavailable_rules) for rule in task['rules']]
    if parent:
        before, after = _locate(parent), _locate(score)
        changed = {eid for eid in before.keys() | after.keys() if before.get(eid) != after.get(eid)}
        locked = changed.intersection(task.get('locked_event_ids', []))
        if locked:
            counterexamples.append({'kind': 'locked_event_modified', 'event_ids': sorted(locked)})
        if task['task_type'] == 'continuation' and changed.intersection(before):
            counterexamples.append({'kind': 'prefix_modified', 'event_ids': sorted(changed.intersection(before))})
        window = task.get('writable_window')
        if window is not None:
            outside = [eid for eid in changed if any(not _inside_window(row[1], row[2], window)
                                                      for row in (before.get(eid), after.get(eid)) if row)]
            if outside:
                counterexamples.append({'kind': 'outside_writable_window', 'event_ids': sorted(outside)})
    domains = task['input'].get('allowed_pitches')
    if domains is not None:
        protected = set(task.get('locked_event_ids', []))
        if task['task_type'] == 'continuation':
            protected.update(_locate(parent))
        for eid, (vi, start, end, event) in _locate(score).items():
            if eid in protected or not _inside_window(start, end, task.get('writable_window')):
                continue
            if event['pitch'] is not None and _midi_pitch(event['pitch']) not in domains[vi]:
                counterexamples.append({'kind': 'allowed_pitches', 'part': data['names'][vi], 'event': eid,
                                        'key': _midi_pitch(event['pitch'])})
    patterns = _requested_durations(task, data, parent)
    if patterns is not None:
        for vi, voice in enumerate(score['voices']):
            actual = [_beat(event['duration']) for event in voice]
            if actual != patterns[vi]:
                counterexamples.append({'kind': 'durations', 'part': data['names'][vi],
                                        'expected': list(map(str, patterns[vi])), 'actual': list(map(str, actual))})
    if all(event['pitch'] is None for voice in score['voices'] for event in voice):
        counterexamples.append({'kind': 'silence'})
    complete = not any(v['kind'] in ('silence', 'form_length') for v in counterexamples)
    unavailable = [x['rule_id'] for x in rule_results if x['layer'] == 'uncheckable']
    hard_unavailable = unavailable_rules - {r['id'] for r in data['rules'] if r.get('severity') == 'soft'}
    accepted = (not counterexamples and not hard_unavailable
                and all(item['valid'] is True for item in rule_results if item['severity'] == 'hard'))
    soft_terms = [t for t in report['terms'] if t['preference_id'] not in unavailable_rules]
    soft_cost = float(sum(Fraction(*t['exact_cost']) for t in soft_terms))
    return ScoreResult(task['task_id'], True, complete, 'passed' if accepted else 'failed',
                       float(accepted), rule_results, soft_cost, soft_terms,
                       {'declared': len(task['rules']), 'checked': sum(x['applicable'] for x in rule_results),
                        'uncheckable': unavailable,
                        'not_applicable': [x['rule_id'] for x in rule_results if x['layer'] == 'not_applicable']},
                       projection, counterexamples, certificate, audit, digest(score))


def _locate(score):
    events = {}
    for vi, voice in enumerate(score['voices']):
        cursor = Fraction(0)
        for event in voice:
            finish = cursor + Fraction(*event['duration'])
            events[event['id']] = (vi, cursor, finish, event)
            cursor = finish
    return events


def _beat(value):
    return Fraction(*value) if isinstance(value, (list, tuple)) else Fraction(str(value))


def _inside_window(start, end, window):
    return window is None or _beat(window['start']) <= start < end <= _beat(window['end'])


_CHORALE = {'spelling', 'chorale_duration', 'actual_inversion', 'chord_tone', 'register', 'spacing',
            'inversion', 'distribution', 'function', 'cadence', 'resolution', 'leap', 'voice_leading', 'overlap'}


def _requested_durations(task, data, parent):
    values = task['input'].get('durations')
    if values is None:
        return None
    if not isinstance(values, list) or not values:
        raise BenchmarkError('durations must be a nonempty list')
    rhythm = [_beat(value) for value in values]
    if min(rhythm) <= 0:
        raise BenchmarkError('durations must be positive')
    end = _beat(data['width']) * data['bars']
    total = sum(rhythm)
    patterns = []
    for vi in range(len(data['names'])):
        prefix = []
        if task['task_type'] == 'continuation':
            prefix = [_beat(e['duration']) for e in parent['voices'][vi]]
        pattern = rhythm if total == end else prefix + rhythm
        if sum(pattern) != end or pattern[:len(prefix)] != prefix:
            raise BenchmarkError('durations must cover the score and preserve the continuation prefix')
        patterns.append(pattern)
    return patterns


def _task_context(task):
    try:
        source = task['input']['plan']
        plan = source if isinstance(source, Plan) else Plan.restore(source)
        data = plan.data
        spans = track(data)
        harmony = task.get('harmony')
        if not isinstance(harmony, list) or len(harmony) != len(spans) or any(
                symbol not in span['choices'] for symbol, span in zip(harmony, spans)):
            raise BenchmarkError('task harmony must match the Composer plan')
        if task['task_type'] not in TASK_TYPES:
            raise BenchmarkError('unsupported task type')
        known = {'range', 'form_length'} | {r['id'] for r in data['rules']}
        if 'parallel-perfect' in known:
            known.add('parallel_perfect')
        if 'track' in data:
            known.update({'actual_inversion', 'chord_tone', 'function', 'resolution', 'cadence'})
        if data.get('chorale'):
            known.update(_CHORALE | {'satb', 'chorale'})
        rules = task['rules']
        if not rules or not isinstance(rules, list) or len(set(rules)) != len(rules) or set(rules) - known:
            raise BenchmarkError('empty, unknown or duplicate task rules')
        if task['task_type'] == 'local_edit' and task.get('writable_window') is None:
            raise BenchmarkError('local edit requires a writable window')
        parent = copy.deepcopy(task['input'].get('score'))
        domains = task['input'].get('allowed_pitches')
        if domains is not None:
            if not isinstance(domains, list) or len(domains) != len(data['names']):
                raise BenchmarkError('one pitch domain required per part')
            for name, domain in zip(data['names'], domains):
                low, high = data['parts'][name]
                if not isinstance(domain, list) or not domain or any(
                        type(key) is not int or not low <= key <= high for key in domain):
                    raise BenchmarkError(f'invalid pitch domain for {name}')
        _requested_durations(task, data, parent)
        locks = task.get('locked_event_ids', [])
        window = task.get('writable_window')
        if parent is None:
            if task['task_type'] != 'constrained_generation' or locks or window is not None:
                raise BenchmarkError('task requires an input score')
            return plan, None
        _normalize_score(parent)
        if len(parent['voices']) != len(data['names']) or set(locks) - _locate(parent).keys():
            raise BenchmarkError('input parts or locked event IDs do not match the task')
        end = _beat(data['width']) * data['bars']
        lengths = [sum(_beat(e['duration']) for e in voice) for voice in parent['voices']]
        if task['task_type'] == 'continuation' and any(length >= end for length in lengths):
            raise BenchmarkError('continuation prefix must leave room for new events')
        if task['task_type'] == 'local_edit' and any(length != end for length in lengths):
            raise BenchmarkError('edit input must cover the plan')
        if window is not None and not 0 <= _beat(window['start']) < _beat(window['end']) <= end:
            raise BenchmarkError('invalid writable window')
        return plan, parent
    except (KeyError, TypeError, ValueError, IndexError, AttributeError, ZeroDivisionError) as error:
        raise BenchmarkError(f'invalid task: {error}') from error


def _rule_result(rule, data, report, unavailable):
    key = 'parallel-perfect' if rule == 'parallel_perfect' else rule
    config = next((r for r in data['rules'] if r['id'] == key), {})
    severity = config.get('severity', 'hard')
    failures = [v for v in report['violations'] if v.get('rule', v['kind']) == key]
    if key in unavailable:
        checks, failures = [], []
    elif key == 'range':
        checks = [x for x in report['allocation'] if x['key'] is not None]
    elif key == 'form_length':
        checks = report['totals']
    elif key == 'parallel-perfect':
        windows = report['windows']
        checks = [{'start': b['start'], 'voices': pair} for a, b in zip(windows, windows[1:])
                  for pair in b['pairs'] if pair in a['pairs']]
        failures = report['parallels']
    elif config:
        formal = next(item for item in report['formal_rules'] if item['rule']['id'] == key)
        checks = formal['checks']
        if severity == 'soft':
            failures = [dict(kind='formal_rule', rule=key, **row) for row in checks if not row['valid']]
    elif key == 'spelling':
        checks = [x for x in report['allocation'] if x['key'] is not None]
    elif key in ('satb', 'chorale'):
        checks = [x for x in report['part_writing'] if x['kind'] in _CHORALE]
        failures = [x for x in report['violations'] if x['kind'] in _CHORALE]
    elif key == 'chorale_duration':
        checks = report['harmony']
    else:
        checks = [x for x in report['part_writing'] if x['kind'] == key]
    layer = 'program' if checks else 'uncheckable' if key in unavailable else 'not_applicable'
    return {'rule_id': rule, 'severity': severity, 'layer': layer, 'applicable': bool(checks),
            'valid': not failures if checks else None, 'coverage': len(checks), 'checks': checks,
            'violations': failures, 'reason': None if checks else layer}


def task_request(task: dict, budget: dict) -> dict:
    for field in ('max_retries', 'max_tokens'):
        if field in budget and (type(budget[field]) is not int or budget[field] < 0):
            raise BenchmarkError(f'invalid budget field: {field}')
    seconds = budget.get('max_seconds_per_task', 0)
    if type(seconds) not in (int, float) or not 0 <= seconds < float('inf'):
        raise BenchmarkError('invalid time budget')
    request = {'task_id': task['task_id'], 'task_version': task['version'],
               'task_type': task['task_type'], 'rules': task['rules'], 'harmony': task.get('harmony'),
               'locked_event_ids': task.get('locked_event_ids', []),
               'writable_window': task.get('writable_window'), 'input': task['input'], 'budget': budget}
    if _contains_answer_key(request):
        raise BenchmarkError('model requests must be target-free')
    return copy.deepcopy(request)


def _generate(adapter, request):
    budget = request['budget']
    attempts = []
    started = time.monotonic()
    for index in range(budget.get('max_retries', 0) + 1):
        try:
            response = json.loads(canonical(adapter.generate(copy.deepcopy(request))))
        except Exception as error:
            status = 'timeout' if isinstance(error, (TimeoutError, subprocess.TimeoutExpired)) else 'adapter_error'
            response = {'error': str(error)}
        else:
            status = 'returned'
        elapsed = time.monotonic() - started
        attempts.append({'attempt': index + 1, 'status': status, 'elapsed_seconds': elapsed,
                         'response_hash': digest(response), **(response if status != 'returned' else {})})
        if status != 'adapter_error' or elapsed > budget.get('max_seconds_per_task', float('inf')):
            break
    return response, attempts


def _generation_failure(response, attempts, budget):
    last = attempts[-1]
    if last['elapsed_seconds'] > budget.get('max_seconds_per_task', float('inf')):
        return {'status': 'timeout', 'reward': 0.0}
    if last['status'] != 'returned':
        return {'status': last['status'], 'reward': 0.0}
    usage = response.get('usage') if isinstance(response, dict) else None
    if 'max_tokens' in budget and isinstance(usage, dict):
        tokens = usage.get('completion_tokens', usage.get('output_tokens'))
        if tokens is not None and (type(tokens) is not int or not 0 <= tokens <= budget['max_tokens']):
            return {'status': 'token_budget_exceeded', 'reward': 0.0}
    return None


class Benchmark:
    def __init__(self, tasks: list[dict], profile: dict):
        self.profile = copy.deepcopy(profile)
        validate_corpus(tasks)
        all_tasks = copy.deepcopy(tasks)
        if any(task['split'] == 'test' for task in all_tasks):
            raise BenchmarkError('test task inputs must be loaded by FrozenTestExecutor from a separate file')
        if any(task['split'] == 'dev' and (task.get('target') is not None or _contains_answer_key(task['input']))
               for task in all_tasks):
            raise BenchmarkError('dev answers must be withheld from ordinary task records')
        self.tasks = all_tasks
        self.by_id = {task['task_id']: task for task in self.tasks}
        if len(self.by_id) != len(self.tasks):
            raise BenchmarkError('duplicate task_id')

    def score(self, task_id: str, candidate: Any, input_format: str = 'json') -> ScoreResult:
        if task_id not in self.by_id:
            raise BenchmarkError(f'unknown task_id or split: {task_id}')
        return audit_candidate(self.by_id[task_id], candidate, input_format=input_format)

    def run(self, task_id: str, adapter, *, output_dir: str | Path, budget: dict) -> dict:
        task = self.by_id[task_id]
        if task['split'] == 'test':
            raise BenchmarkError('test tasks are only accessible through FrozenTestExecutor')
        request = task_request(task, budget)
        response, attempts = _generate(adapter, request)
        record = {'schema': 'musiclib.benchmark.run', 'version': 1, 'run_id': str(uuid.uuid4()),
                  'task_id': task_id, 'task_hash': digest(task),
                  'task_version': task['version'], 'split': task['split'], 'request': request,
                  'response': response, 'response_hash': digest(response),
                  'attempts': attempts, 'adapter': adapter.metadata(), 'budget': budget,
                  'elapsed_seconds': attempts[-1]['elapsed_seconds']}
        record['score'] = (_generation_failure(response, attempts, budget) or
                           self.score(task_id, response if isinstance(response, dict) else None,
                                      budget.get('format', 'json')).to_dict())
        destination = Path(output_dir) / f'{record["run_id"]}.json'
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        return record


class CallableAdapter:
    """Adapter for a user-supplied model callable with immutable run metadata."""
    def __init__(self, generate, *, name: str, model_version: str, model_hash: str,
                 configuration: dict):
        if not callable(generate) or not name or not model_version or not model_hash:
            raise BenchmarkError('adapter requires callable, name, model_version and immutable model_hash')
        self._generate = generate
        self._metadata = {'name': name, 'model_version': model_version, 'model_hash': model_hash,
                          'configuration': copy.deepcopy(configuration),
                          'configuration_hash': digest(configuration)}

    def generate(self, request: dict):
        return self._generate(copy.deepcopy(request))

    def metadata(self) -> dict:
        return copy.deepcopy(self._metadata)


class CommandAdapter:
    """JSON-over-stdin local model adapter with a fixed command and timeout."""
    def __init__(self, command: list[str], *, name: str, model_version: str, model_hash: str,
                 configuration: dict, timeout_seconds: float):
        if not command or not model_hash or timeout_seconds <= 0:
            raise BenchmarkError('command adapter requires command, model hash and positive timeout')
        self.command = list(command)
        self.timeout_seconds = timeout_seconds
        self._metadata = {'name': name, 'model_version': model_version, 'model_hash': model_hash,
                          'command': self.command, 'configuration': copy.deepcopy(configuration),
                          'configuration_hash': digest(configuration),
                          'timeout_seconds': timeout_seconds}

    def generate(self, request: dict):
        completed = subprocess.run(self.command, input=canonical(request), stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, timeout=self.timeout_seconds, check=False)
        if completed.returncode:
            raise BenchmarkError(f'command adapter exit={completed.returncode}: ' +
                                 completed.stderr.decode('utf-8', errors='replace')[-4000:])
        try:
            return json.loads(completed.stdout)
        except (json.JSONDecodeError, UnicodeDecodeError):
            return {'raw_stdout': completed.stdout.decode('utf-8', errors='replace'), 'error': 'invalid JSON'}

    def metadata(self) -> dict:
        return copy.deepcopy(self._metadata)


class _FrozenSubmission:
    def __init__(self, task_input_path: Path, *, frozen_manifest: dict, adapter,
                 ledger_path: str | Path, audit_root: str | Path):
        if not frozen_manifest.get('model_hash') or not frozen_manifest.get('configuration_hash'):
            raise BenchmarkError('frozen test requires model and inference configuration hashes')
        if type(frozen_manifest.get('submission_limit')) is not int or frozen_manifest['submission_limit'] < 1:
            raise BenchmarkError('frozen test manifest requires a positive submission_limit')
        config = frozen_manifest.get('configuration')
        if not isinstance(config, dict) or not isinstance(config.get('budgets'), dict) or digest(config) != frozen_manifest['configuration_hash']:
            raise BenchmarkError('frozen test requires the original configuration and budget')
        self._input_path = task_input_path.resolve()
        self._adapter = adapter
        self._manifest = copy.deepcopy(frozen_manifest)
        self._manifest_hash = digest(self._manifest)
        self._ledger_path = Path(ledger_path).resolve()
        self._audit_root = Path(audit_root).resolve()
        self._load_tasks()

    def _load_tasks(self):
        tasks = _test_inputs(json.loads(self._input_path.read_text(encoding='utf-8')))
        hashes = {key: digest(task) for key, task in tasks.items()}
        if hashes != self._manifest.get('test_task_hashes'):
            raise BenchmarkError('test input differs from frozen task hashes')
        for task in tasks.values():
            _check_rights(task)
            _task_context(task)
            task_request(task, self._manifest['configuration']['budgets'])
        return tasks

    def _read_ledger(self) -> dict:
        if not self._ledger_path.exists():
            return {'schema': 'musiclib.benchmark.test-ledger', 'version': 1,
                    'manifest_hash': self._manifest_hash, 'submissions': []}
        try:
            ledger = json.loads(self._ledger_path.read_text(encoding='utf-8'))
        except (OSError, json.JSONDecodeError) as error:
            raise BenchmarkError(f'test submission ledger is unreadable: {error}') from error
        if ledger.get('schema') != 'musiclib.benchmark.test-ledger' or ledger.get('version') != 1:
            raise BenchmarkError('test submission ledger schema is invalid')
        return ledger

    def _write_ledger(self, ledger: dict) -> None:
        self._ledger_path.parent.mkdir(parents=True, exist_ok=True)
        temporary = self._ledger_path.with_suffix(self._ledger_path.suffix + '.tmp')
        temporary.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        temporary.replace(self._ledger_path)

    def run(self) -> dict:
        self._ledger_path.parent.mkdir(parents=True, exist_ok=True)
        lock = self._ledger_path.with_suffix(self._ledger_path.suffix + '.lock')
        try:
            lock.touch(exist_ok=False)
        except FileExistsError as error:
            raise BenchmarkError('submission ledger is locked') from error
        try:
            return self._submit()
        finally:
            lock.unlink()

    def _submit(self) -> dict:
        adapter = self._adapter
        budget = self._manifest['configuration']['budgets']
        task_store = self._load_tasks()
        ledger = self._read_ledger()
        if ledger.get('manifest_hash') != self._manifest_hash:
            raise BenchmarkError('test ledger belongs to a different frozen manifest')
        submissions = ledger['submissions']
        if len(submissions) >= self._manifest['submission_limit']:
            raise BenchmarkError('hidden test submission limit reached')
        metadata = adapter.metadata()
        if (metadata.get('configuration_hash') != self._manifest['configuration_hash']
                or metadata.get('configuration') != self._manifest['configuration']):
            raise BenchmarkError('adapter configuration differs from the frozen manifest')
        if isinstance(adapter, CommandAdapter) and adapter.timeout_seconds != budget.get('max_seconds_per_task'):
            raise BenchmarkError('command timeout differs from the frozen budget')
        if metadata.get('model_hash') != self._manifest['model_hash']:
            raise BenchmarkError('adapter weights differ from the frozen manifest')
        submission_id = len(submissions) + 1
        ledger['submissions'].append({'submission': submission_id, 'state': 'running',
                                      'model_hash': metadata['model_hash'],
                                      'configuration_hash': metadata['configuration_hash']})
        self._write_ledger(ledger)
        results, audit_records = [], []
        for task_id, task in task_store.items():
            request = task_request(task, {**budget, 'purpose': 'frozen_test'})
            response, attempts = _generate(adapter, request)
            score_data = (_generation_failure(response, attempts, budget) or
                          _score_frozen_response(task, response, budget))
            record = {'task_id': task_id, 'request': request, 'response': response,
                      'response_hash': digest(response), 'score': score_data, 'attempts': attempts,
                      'elapsed_seconds': attempts[-1]['elapsed_seconds']}
            audit_records.append(record)
            results.append(float(score_data.get('reward', 0.0)))
        audit_path = self._audit_root / f'hidden-test-{submission_id}.json'
        audit_path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        summary = {'submission': submission_id, 'n': len(results),
                   'successes': sum(value == 1 for value in results),
                   'success_rate': sum(results) / len(results)}
        with audit_path.open('x', encoding='utf-8') as stream:
            json.dump({'manifest': self._manifest, 'adapter': metadata, 'summary': summary,
                       'records': audit_records}, stream, ensure_ascii=False, indent=2)
        incomplete = any(record['score']['status'] == 'adapter_error' for record in audit_records)
        ledger['submissions'][-1].update({'state': 'incomplete' if incomplete else 'completed',
                                          'audit_file': str(audit_path),
                                          'audit_sha256': hashlib.sha256(audit_path.read_bytes()).hexdigest()})
        self._write_ledger(ledger)
        if incomplete:
            raise BenchmarkError('incomplete hidden run due to adapter failure')
        return summary


def _score_frozen_response(task: dict, response: Any, budget: dict) -> dict:
    raw = response.get('score', response) if isinstance(response, dict) else response
    candidate = response if isinstance(raw, dict) else None
    result = _audit_candidate_impl(task, candidate, input_format=budget.get('format', 'json'))
    return json.loads(canonical(result.to_dict()))


def _contains_answer_key(value: Any) -> bool:
    forbidden = {'target', 'answer', 'standardanswer', 'referencesolution', 'reference',
                 'solution', 'gold', 'goldanswer', 'groundtruth', 'targetscore', 'referencescore'}
    if isinstance(value, dict):
        for key, child in value.items():
            if key == 'plan' and isinstance(child, dict) and (child.get('shares') or child.get('motives')):
                child = copy.deepcopy(child)
                sections = [row[0] for row in child.get('sections', []) if isinstance(row, list) and len(row) == 2]
                parts = child.get('parts')
                if not isinstance(child.get('motives', []), list) or not isinstance(child.get('shares', []), list):
                    return True
                for link in child.get('motives', []):
                    if (isinstance(link, dict) and isinstance(parts, dict) and isinstance(link.get('target'), str)
                            and isinstance(link.get('part'), str) and link['target'] in parts and link['part'] in parts
                            and set(link) == {'part', 'target', 'start', 'end', 'at', 'transpose', 'axis', 'reverse', 'stretch'}):
                        del link['target']
                for link in child.get('shares', []):
                    if (isinstance(link, dict) and isinstance(link.get('target'), str)
                            and link['target'] in sections and link.get('source') in sections
                            and set(link) == {'part', 'target_part', 'source', 'target', 'fields', 'transpose'}):
                        del link['target']
            if str(key).casefold().replace('_', '').replace('-', '') in forbidden or _contains_answer_key(child):
                return True
        return False
    if isinstance(value, list):
        return any(_contains_answer_key(item) for item in value)
    return False


def _test_inputs(payload: Any) -> dict[str, dict]:
    tasks = payload.get('tasks') if isinstance(payload, dict) and set(payload) == {'tasks'} else payload
    if not isinstance(tasks, list) or not tasks:
        raise BenchmarkError('frozen test input file must contain a nonempty task list')
    result = {}
    for task in tasks:
        if not isinstance(task, dict) or task.get('split') != 'test' or _contains_answer_key(task):
            raise BenchmarkError('frozen test requires target-free test inputs')
        _required(task, ('task_id', 'version', 'task_type', 'rules', 'input'), 'test task')
        if not isinstance(task['input'], dict) or not isinstance(task['task_id'], str) or not task['task_id']:
            raise BenchmarkError('invalid test task input or ID')
        if task['task_id'] in result:
            raise BenchmarkError('duplicate test task ID')
        result[task['task_id']] = task
    return result


class FrozenTestExecutor:
    __slots__ = ('__submit',)

    def __init__(self, submit):
        self.__submit = submit

    def run(self) -> dict:
        return self.__submit()


def load_frozen_test_executor(task_input_path: str | Path, *, frozen_manifest: dict, adapter,
                              ledger_path: str | Path, audit_root: str | Path):
    backend = _FrozenSubmission(Path(task_input_path), frozen_manifest=frozen_manifest, adapter=adapter,
                                ledger_path=ledger_path, audit_root=audit_root)
    return FrozenTestExecutor(backend.run)


def replay_test_audit(audit_path: str | Path, task_input_path: str | Path, *, ledger_path: str | Path) -> dict:
    """Recompute every stored final score from the audit file and separate target-free task inputs."""
    audit_file = Path(audit_path)
    task_file = Path(task_input_path)
    try:
        raw = audit_file.read_bytes()
        audit = json.loads(raw)
        ledger = json.loads(Path(ledger_path).read_text(encoding='utf-8'))
        payload = json.loads(task_file.read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as error:
        raise BenchmarkError(f'audit replay input is unreadable: {error}') from error
    task_map = _test_inputs(payload)
    audit_hash = hashlib.sha256(raw).hexdigest()
    submission = audit['summary']['submission']
    manifest = audit['manifest']
    if ledger.get('manifest_hash') != digest(manifest) or not any(
            row.get('submission') == submission and row.get('state') == 'completed'
            and row.get('audit_sha256') == audit_hash for row in ledger['submissions']):
        raise BenchmarkError('audit file does not match the completed submission ledger')
    if manifest.get('test_task_hashes') != {key: digest(task) for key, task in task_map.items()}:
        raise BenchmarkError('audit test task hashes differ from the frozen manifest')
    budget = manifest['configuration']['budgets']
    records = audit['records']
    record_ids = [record.get('task_id') for record in records]
    if len(record_ids) != len(set(record_ids)) or set(record_ids) != set(task_map):
        raise BenchmarkError('audit records do not match the frozen test task IDs')
    differences, successes = [], 0
    for record in records:
        task_id = record['task_id']
        task = task_map[task_id]
        if digest(record.get('response')) != record.get('response_hash'):
            differences.append({'task_id': task_id, 'reason': 'response hash does not match archived response'})
        if record['request'] != task_request(task, {**budget, 'purpose': 'frozen_test'}):
            raise BenchmarkError(f'audit request differs from frozen task {task_id}')
        attempts = record['attempts']
        if (not 1 <= len(attempts) <= budget.get('max_retries', 0) + 1
                or attempts[-1]['elapsed_seconds'] != record['elapsed_seconds']
                or attempts[-1]['response_hash'] != record['response_hash']
                or any(a['status'] != 'adapter_error' for a in attempts[:-1])
                or attempts[-1]['status'] not in ('adapter_error', 'timeout', 'returned')
                or attempts[-1]['status'] != 'returned' and record['response'] != {'error': attempts[-1]['error']}):
            raise BenchmarkError(f'audit attempts differ from generation record for {task_id}')
        recalculated = (_generation_failure(record['response'], attempts, budget) or
                        _score_frozen_response(task, record['response'], budget))
        successes += int(recalculated['reward'] == 1)
        if recalculated != record['score']:
            differences.append({'task_id': task_id, 'stored': record['score'], 'recalculated': recalculated})
    summary = {'submission': submission, 'n': len(records), 'successes': successes,
               'success_rate': successes / len(records)}
    if summary != audit['summary']:
        differences.append({'stored': audit['summary'], 'recalculated': summary})
    return {'audit_sha256': audit_hash, 'summary': summary, 'records': len(records),
            'matches': not differences, 'differences': differences}


def validate_corpus(tasks: list[dict]) -> dict:
    groups: dict[str, set[str]] = defaultdict(set)
    domains, ids = set(), set()
    items, sources = [], {}
    for task in tasks:
        _required(task, ('task_id', 'source_group', 'split', 'domain', 'rules', 'input', 'license_id', 'rights'), 'task')
        _check_rights(task)
        for key in ('source_uri', 'content_sha256'):
            value = task['rights'][key]
            if value and sources.setdefault((key, value), task['split']) != task['split']:
                raise BenchmarkError(f'{key} crosses splits')
        if task['split'] not in SPLITS:
            raise BenchmarkError(f"invalid split: {task['split']}")
        if task['task_id'] in ids:
            raise BenchmarkError(f"duplicate task_id: {task['task_id']}")
        ids.add(task['task_id'])
        groups[task['source_group']].add(task['split'])
        domains.add(task['domain'])
        for value in (task['input'].get('score'), task.get('target')):
            if not isinstance(value, dict):
                continue
            score = value.get('score', value)
            if isinstance(score, dict) and 'voices' in score:
                items.append((task['task_id'], task['split'], _fingerprint(score)))
    leakage = {group: sorted(splits) for group, splits in groups.items() if len(splits) > 1}
    if leakage:
        raise BenchmarkError(f'source group crosses splits: {leakage}')
    if not tasks:
        raise BenchmarkError('corpus must contain at least one task')
    near_duplicates = []
    for index, (left_id, left_split, left) in enumerate(items):
        for right_id, right_split, right in items[index + 1:]:
            if left_split != right_split and _similarity(left, right) >= 0.9:
                near_duplicates.append([left_id, right_id])
    if near_duplicates:
        raise BenchmarkError(f'cross-task exact/near duplicates require manual grouping: {near_duplicates[:20]}')
    licenses = sorted({task['license_id'] for task in tasks})
    return {'tasks': len(tasks), 'domains': sorted(domains), 'licenses': licenses,
            'source_groups': len(groups), 'near_duplicate_pairs': near_duplicates}


def _fingerprint(score):
    normalized = _normalize_score(copy.deepcopy(score))
    return [[(None if e['pitch'] is None else _midi_pitch(e['pitch']), _beat(e['duration']))
             for e in voice] for voice in normalized['voices']]


def _similarity(left, right):
    width = max(sum(map(len, left)), sum(map(len, right)))
    aligned = [(x, y) for a, b in zip(left, right) for x, y in zip(a, b)]
    best = sum(x == y for x, y in aligned) / width
    if best >= 0.9:
        return best
    for a in left:
        for b in right:
            short, long = sorted((a, b), key=len)
            if len(short) < 4:
                continue
            for start in range(len(long) - len(short) + 1):
                shifts = Counter(x - y for (x, dx), (y, dy) in zip(short, long[start:])
                                 if dx == dy and x is not None and y is not None)
                rests = sum(x == y and x[0] is None for x, y in zip(short, long[start:]))
                if shifts:
                    best = max(best, (max(shifts.values()) + rests) / len(short))
                if best >= 0.9:
                    return best
    return best


def _check_rights(task):
    license_id, rights = task.get('license_id'), task.get('rights')
    if not isinstance(license_id, str) or not license_id.strip() or not isinstance(rights, dict):
        raise BenchmarkError('task requires an explicit license ID and rights record')
    if not isinstance(task.get('source_group'), str) or not task['source_group'].strip():
        raise BenchmarkError('task requires a source group')
    _required(rights, ('training_allowed', 'redistribution_allowed', 'source_uri', 'content_sha256'), 'rights')
    if any(type(rights[k]) is not bool for k in ('training_allowed', 'redistribution_allowed')):
        raise BenchmarkError('training and redistribution rights must be explicit booleans')
    uri, content_hash = rights['source_uri'], rights['content_sha256']
    if license_id != 'project-generated' and (not uri or not content_hash):
        raise BenchmarkError('external sources require source_uri and content_sha256')
    if uri is not None and (not isinstance(uri, str) or not uri.strip()):
        raise BenchmarkError('source_uri must be a nonempty string or null')
    if content_hash is not None and (not isinstance(content_hash, str) or len(content_hash) != 64
                                     or any(char not in '0123456789abcdef' for char in content_hash)):
        raise BenchmarkError('content_sha256 must be a lowercase 64-character SHA-256')


def _require_training_rights(task: dict) -> None:
    _check_rights(task)
    if task['split'] != 'train':
        raise BenchmarkError('training export accepts train tasks only')
    if not task.get('rights', {}).get('training_allowed'):
        raise BenchmarkError(f"task {task['task_id']} has no recorded training permission")


def training_manifest(tasks: list[dict]) -> dict:
    validate_corpus(tasks)
    selected = [task for task in tasks if task['split'] == 'train']
    if not selected:
        raise BenchmarkError('training manifest requires at least one train task')
    for task in selected:
        _require_training_rights(task)
    return {'schema': 'musiclib.benchmark.training-manifest', 'version': 1,
            'task_ids': [task['task_id'] for task in selected],
            'source_groups': sorted({task['source_group'] for task in selected}),
            'task_hashes': {task['task_id']: digest(task) for task in selected},
            'license_ids': sorted({task['license_id'] for task in selected}),
            'task_count': len(selected),
            'excluded_counts': {split: sum(task['split'] == split for task in tasks) for split in ('dev', 'test')}}


def make_sft(task: dict, candidates: list[dict]) -> list[dict]:
    _require_training_rights(task)
    rows = []
    for candidate in candidates:
        result = audit_candidate(task, candidate)
        if result.reward:
            target, _ = _load_score(candidate, 'json')
            if digest(target) != result.score_hash:
                raise BenchmarkError('training candidate changed after scoring')
            rows.append({'task_id': task['task_id'], 'input': copy.deepcopy(task['input']),
                         'target': target, 'source_group': task['source_group'],
                         'rule_version': task['version'], 'evidence': result.to_dict()})
    return rows


def make_preferences(task: dict, left: dict, right: dict, *, soft_preferences: dict | None = None) -> dict | None:
    _require_training_rights(task)
    a, b = audit_candidate(task, left), audit_candidate(task, right)
    if any(not item.parseable or item.coverage['uncheckable'] for item in (a, b)):
        return None
    if a.reward == b.reward == 0:
        return None
    if a.reward == b.reward and a.soft_cost == b.soft_cost:
        return None
    choose_left = a.reward > b.reward or (a.reward == b.reward == 1 and a.soft_cost < b.soft_cost)
    chosen, rejected = (left, right) if choose_left else (right, left)
    losing = b if choose_left else a
    left_soft = {(item.get('preference_id'), item.get('part'), item.get('formal_rule')): item.get('exact_cost')
                 for item in a.soft_terms}
    right_soft = {(item.get('preference_id'), item.get('part'), item.get('formal_rule')): item.get('exact_cost')
                  for item in b.soft_terms}
    soft_differences = sorted({key[0] for key in left_soft.keys() | right_soft.keys()
                               if left_soft.get(key) != right_soft.get(key)})
    reasons = {x['rule_id'] for x in losing.rule_results if x['valid'] is False and x['severity'] == 'hard'}
    reasons.update(x.get('rule', x['kind']) for x in losing.counterexamples)
    return {'task_id': task['task_id'], 'chosen': copy.deepcopy(chosen), 'rejected': copy.deepcopy(rejected),
            'difference_rules': sorted(reasons | set(soft_differences)),
            'soft_preferences': copy.deepcopy(soft_preferences or {}),
            'soft_cost': {'chosen': (a if choose_left else b).soft_cost, 'rejected': losing.soft_cost},
            'rule_version': task['version']}


def batch_reward(benchmark: Benchmark, rows: list[dict]) -> list[dict]:
    rewards = []
    for row in rows:
        task = benchmark.by_id.get(row.get('task_id'))
        if task is None:
            raise BenchmarkError('batch reward accepts train task IDs only')
        _require_training_rights(task)
        score = benchmark.score(task['task_id'], row.get('output'), row.get('format', 'json'))
        update_allowed = not (score.projection.get('lost_fields') and score.coverage['uncheckable'])
        rewards.append({'task_id': task['task_id'], 'candidate_id': row.get('candidate_id'),
                        'parseable': score.parseable, 'complete': score.complete,
                        'rule_results': score.rule_results, 'violations': score.counterexamples,
                        'soft_cost': score.soft_cost, 'update_allowed': update_allowed,
                        'reward': score.reward if update_allowed else None, 'evidence': score.to_dict()})
    return rewards


class SymbolicMarkovModel:
    """CPU symbolic transition model fit only on supplied training sequences."""
    def __init__(self, seed: int = 0):
        self.seed = seed
        self.transitions: dict[tuple[int, int], Counter] = {}
        self.starts: Counter = Counter()
        self.training_hash: str | None = None
        self.examples = 0

    def fit(self, sequences: list[list[int]]) -> 'SymbolicMarkovModel':
        if not sequences or any(len(seq) < 2 for seq in sequences):
            raise BenchmarkError('training sequences need at least two symbols')
        if any(type(pitch) is not int or not 0 <= pitch <= 127 for sequence in sequences for pitch in sequence):
            raise BenchmarkError('training pitches must be MIDI integers in 0..127')
        transitions: dict[tuple[int, int], Counter] = defaultdict(Counter)
        starts: Counter = Counter()
        for seq in sequences:
            starts[seq[0]] += 1
            for previous, current in zip(seq, seq[1:]):
                transitions[(previous % 12, (current - previous) % 12)][current] += 1
        self.transitions, self.starts = dict(transitions), starts
        self.training_hash = digest(sequences)
        self.examples = len(sequences)
        return self

    def generate(self, length: int, *, start_pitch: int = 60, allowed: list[int] | None = None) -> list[int]:
        if not self.training_hash:
            raise BenchmarkError('model must be trained before generation')
        if length < 1:
            raise BenchmarkError('length must be positive')
        vocabulary = set(range(48, 85) if allowed is None else allowed)
        if any(type(pitch) is not int or not 0 <= pitch <= 127 for pitch in vocabulary):
            raise BenchmarkError('allowed pitches must be MIDI integers in 0..127')
        if not vocabulary or start_pitch not in vocabulary:
            raise BenchmarkError('start pitch must be included in a nonempty allowed domain')
        rng, result = random.Random(self.seed), [start_pitch]
        for _ in range(length - 1):
            pitch = result[-1]
            distribution = Counter()
            for (pc, interval), counts in self.transitions.items():
                if pc == pitch % 12:
                    for note, count in counts.items():
                        if note in vocabulary:
                            distribution[note] += count
            if not distribution:
                candidates = [n for n in vocabulary if n % 12 == pitch % 12]
                distribution.update({n: 1 for n in candidates})
            population, weights = zip(*sorted(distribution.items()))
            result.append(rng.choices(population, weights=weights, k=1)[0])
        return result

    def serialize(self) -> str:
        payload = {'schema': 'musiclib.benchmark.symbolic-markov', 'version': 1,
                   'seed': self.seed, 'training_hash': self.training_hash, 'examples': self.examples,
                   'starts': {str(k): v for k, v in self.starts.items()},
                   'transitions': {f'{k[0]}:{k[1]}': dict(v) for k, v in self.transitions.items()}}
        return json.dumps(payload, indent=2) + '\n'

    def save(self, path: str | Path) -> None:
        Path(path).write_text(self.serialize(), encoding='utf-8')

    @classmethod
    def load(cls, path: str | Path) -> 'SymbolicMarkovModel':
        payload = json.loads(Path(path).read_text(encoding='utf-8'))
        if payload.get('schema') != 'musiclib.benchmark.symbolic-markov' or payload.get('version') != 1:
            raise BenchmarkError('unsupported model checkpoint')
        model = cls(payload['seed'])
        model.training_hash, model.examples = payload['training_hash'], payload['examples']
        model.starts = Counter({int(k): int(v) for k, v in payload['starts'].items()})
        model.transitions = {tuple(map(int, k.split(':'))): Counter({int(a): int(b) for a, b in v.items()}) for k, v in payload['transitions'].items()}
        return model


def evaluate_pair(initial: list[dict], updated: list[dict], *, seed: int = 0,
                  repetitions: int = 2000, groups: list[str] | None = None) -> dict:
    if len(initial) != len(updated) or not initial:
        raise BenchmarkError('paired evaluations need the same nonempty task list')
    if groups is not None and len(groups) != len(initial):
        raise BenchmarkError('group labels must match task count')
    deltas = [float(b) - float(a) for a, b in zip(initial, updated)]
    labels = groups or [str(index) for index in range(len(deltas))]
    grouped: dict[str, list[float]] = defaultdict(list)
    for label, delta in zip(labels, deltas):
        grouped[label].append(delta)
    keys = list(grouped)
    rng = random.Random(seed)
    samples = []
    for _ in range(repetitions):
        selected = rng.choices(keys, k=len(keys))
        sample = [delta for key in selected for delta in grouped[key]]
        samples.append(sum(sample) / len(sample))
    ordered = sorted(samples)
    return {'n': len(deltas), 'groups': len(grouped), 'mean_difference': sum(deltas) / len(deltas),
            'ci95': [ordered[int(0.025 * repetitions)], ordered[min(repetitions - 1, int(0.975 * repetitions))]],
            'seed': seed, 'repetitions': repetitions, 'sampling_unit': 'source_group'}


def score_distribution(sequences: list[list[int]], reference: list[list[int]],
                       training_sequences: list[list[int]]) -> dict:
    """MusPy descriptive metrics, mgeval-compatible piano-roll metrics and train-only embedding FMD."""
    if not sequences or not reference or not training_sequences:
        raise BenchmarkError('generated, reference and training sequence sets must be nonempty')
    import muspy
    import numpy as np
    from scipy.linalg import sqrtm

    def muspy_music(sequence):
        notes = [muspy.Note(time=index * 100, pitch=int(pitch), duration=100, velocity=64)
                 for index, pitch in enumerate(sequence)]
        return muspy.Music(resolution=100, tracks=[muspy.Track(notes=notes)])

    def mgeval_roll(sequence):
        # One symbolic event occupies one 100 Hz frame. The first instrument is the sole track.
        roll = np.zeros((128, len(sequence)), dtype=np.uint8)
        for frame, pitch in enumerate(sequence):
            if not 0 <= int(pitch) <= 127:
                raise BenchmarkError('MIDI pitch must be in 0..127')
            roll[int(pitch), frame] = 1
        return roll

    generated_muspy = [muspy_music(x) for x in sequences]
    reference_muspy = [muspy_music(x) for x in reference]
    generated_rolls = [mgeval_roll(x) for x in sequences]
    reference_rolls = [mgeval_roll(x) for x in reference]
    gen_pitch_range = [muspy.pitch_range(x) for x in generated_muspy]
    ref_pitch_range = [muspy.pitch_range(x) for x in reference_muspy]
    gen_unique = [muspy.n_pitches_used(x) for x in generated_muspy]
    ref_unique = [muspy.n_pitches_used(x) for x in reference_muspy]
    if min(len(sequences), len(reference), len(training_sequences)) < 2:
        raise BenchmarkError('Fréchet covariance requires at least two generated, reference and train sequences')
    from sklearn.decomposition import PCA
    train_features = np.asarray([_symbol_embedding(x) for x in training_sequences], dtype=float)
    encoder = PCA(n_components=min(8, len(training_sequences) - 1, 12), svd_solver='full').fit(train_features)
    gen_emb = encoder.transform(np.asarray([_symbol_embedding(x) for x in sequences], dtype=float))
    ref_emb = encoder.transform(np.asarray([_symbol_embedding(x) for x in reference], dtype=float))
    encoder_hash = digest({'training': training_sequences, 'components': encoder.components_.tolist(),
                           'mean': encoder.mean_.tolist(),
                           'explained_variance': encoder.explained_variance_.tolist()})

    def frechet(a, b):
        ca, cb = np.atleast_2d(np.cov(a, rowvar=False)), np.atleast_2d(np.cov(b, rowvar=False))
        product = sqrtm(ca @ cb)
        if np.iscomplexobj(product):
            product = product.real
        return float(np.sum((a.mean(0) - b.mean(0)) ** 2) + np.trace(ca + cb - 2 * product))

    return {
        'muspy_pitch_range_mean_gap': abs(float(np.mean(gen_pitch_range) - np.mean(ref_pitch_range))),
        'muspy_n_pitches_used_mean_gap': abs(float(np.mean(gen_unique) - np.mean(ref_unique))),
        'mgeval_pitch_range_mean_gap': abs(float(np.mean([_roll_pitch_range(x) for x in generated_rolls]) - np.mean([_roll_pitch_range(x) for x in reference_rolls]))),
        'mgeval_total_used_pitch_mean_gap': abs(float(np.mean([_roll_total_used_pitch(x) for x in generated_rolls]) - np.mean([_roll_total_used_pitch(x) for x in reference_rolls]))),
        'symbolic_frechet_distance': frechet(gen_emb, ref_emb),
        'embedding': {'encoder': '12-bin pitch-interval histogram plus train-fitted PCA',
                      'training_hash': encoder_hash, 'training_examples': len(training_sequences),
                      'fit_split': 'train', 'frozen': True,
                      'weights': {'components': encoder.components_.tolist(), 'mean': encoder.mean_.tolist(),
                                  'explained_variance': encoder.explained_variance_.tolist()},
                      'license': 'repository license unspecified; no external weights bundled',
                      'n_generated': len(sequences), 'n_reference': len(reference)},
    }


def _roll_pitch_range(roll):
    pitches = np_nonzero_pitch(roll)
    return max(pitches) - min(pitches) if pitches else 0


def _roll_total_used_pitch(roll):
    return len(np_nonzero_pitch(roll))


def np_nonzero_pitch(roll):
    return [index for index, active in enumerate(roll.any(axis=1)) if active]


def _symbol_embedding(sequence):
    counts = Counter((b - a) % 12 for a, b in zip(sequence, sequence[1:]))
    total = max(1, sum(counts.values()))
    return [counts[index] / total for index in range(12)]
