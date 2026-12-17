"""Versioned task, scoring, dataset and training primitives for Musiclib Benchmark."""

from __future__ import annotations

import copy
import hashlib
import json
import math
import random
import sys
import subprocess
import time
import uuid
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
COMPOSER = ROOT / 'Services' / 'Composer'
IO = ROOT / 'Services' / 'IO'
for path in (str(ROOT), str(COMPOSER), str(IO)):
    if path not in sys.path:
        sys.path.insert(0, path)

from Services.Composer.composer import build_score, validate_score, score_events
from Services.Composer.generator_check import verify_plan
from Services.Composer.generator_proof import generator_certificate, audit_generator
from Services.Composer.generator_plan import Plan
from Services.Composer.generator_rules import music_rule
import score_io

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
              license_id: str = 'project-generated', version: int = 1) -> dict:
    if task_type not in TASK_TYPES or split not in SPLITS:
        raise BenchmarkError('unsupported task type or split')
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
    }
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
    validate_score(score)
    score_events(score)
    return score, loss


def _midi_projection(raw: dict) -> tuple[dict, dict]:
    if raw.get('ppqn') != 480:
        raise BenchmarkError('MIDI projection requires PPQN 480')
    notes = sorted(raw.get('notes', []), key=lambda x: (x['start'], x['end']))
    if not notes:
        raise BenchmarkError('MIDI contains no sounding notes')
    events, cursor = [], 0
    names = [('C', 0), ('C', 1), ('D', 0), ('E', -1), ('E', 0), ('F', 0),
             ('F', 1), ('G', 0), ('A', -1), ('A', 0), ('B', -1), ('B', 0)]
    for note in notes:
        if note['start'] < cursor:
            raise BenchmarkError('polyphonic MIDI cannot be projected to one voice without track identity')
        if note['start'] > cursor:
            events.append({'pitch': None, 'duration': [note['start'] - cursor, 480]})
        letter, alter = names[note['key'] % 12]
        pitch = {'letter': letter, 'alter': alter, 'octave': note['key'] // 12 - 1}
        events.append({'pitch': pitch, 'duration': [note['end'] - note['start'], 480]})
        cursor = note['end']
    return build_score([events]), {'source_format': 'midi', 'lost_fields': ['pitch_spelling', 'voice_identity', 'rest_segmentation', 'harmony', 'sections'], 'notes': ['480 PPQN; MIDI key numbers cannot recover enharmonic spelling.']}


def audit_candidate(task: dict, candidate: Any, *, input_format: str = 'json') -> ScoreResult:
    """Independently check a final candidate against its task; model self-ratings are ignored."""
    _required(task, ('task_id', 'task_type', 'rules', 'input'), 'task')
    raw = candidate.get('score') if isinstance(candidate, dict) and 'score' in candidate else candidate
    try:
        score, projection = _load_score(raw, input_format)
    except Exception as error:
        return ScoreResult(task['task_id'], False, False, 'parse_error', 0.0, [], 0.0, [],
                           {'declared': len(task['rules']), 'checked': 0, 'uncheckable': list(task['rules'])},
                           {'source_format': input_format, 'lost_fields': [], 'error': str(error)},
                           [], None, None, None)
    # Input/target lengths are explicit; a valid one-event placeholder cannot satisfy a truncated response.
    empty = all(event['pitch'] is None for voice in score['voices'] for event in voice)
    complete = bool(not empty and len(score['voices']) > 0 and all(score['voices']))
    plan_data = task['input'].get('plan')
    try:
        plan = plan_data if isinstance(plan_data, Plan) else Plan.restore(plan_data) if isinstance(plan_data, dict) else None
    except (KeyError, TypeError, ValueError):
        plan = None
    rule_results, counterexamples, certificate, audit = [], [], None, None
    if plan is not None and task.get('harmony'):
        report = verify_plan(plan, score, task['harmony'])
        certificate = generator_certificate(plan, score, task['harmony'])
        audit_config = task.get('lean_audit')
        if isinstance(audit_config, dict) and {'target', 'lean_root'} <= audit_config.keys():
            audit = audit_generator(plan, score, task['harmony'], audit_config['target'], audit_config['lean_root'])
        else:
            audit = {'status': 'pending_external_kernel_audit', 'program': certificate['program'],
                     'scope': certificate['scope'], 'source_sha256': certificate['source_sha256']}
        complete = complete and report.get('status') == 'passed'
        counterexamples.extend(copy.deepcopy(report.get('violations', [])))
        for rule in task['rules']:
            violations = [v for v in report.get('violations', []) if v.get('rule') == rule or v.get('kind') == rule]
            formal = [x for x in report.get('formal_rules', []) if x['rule'].get('id') == rule]
            if formal:
                checked = [check for item in formal for check in item['checks']]
                violations.extend({'kind': 'formal_rule', 'rule': rule, **check} for check in checked if not check['valid'])
                valid = bool(checked) and all(check['valid'] for check in checked)
            elif rule == 'range':
                checked = report.get('allocation', [])
                valid = bool(checked) and not violations
            elif rule == 'parallel_perfect':
                checked = report.get('parallels', [])
                valid = bool(checked) and not violations
            else:
                checked = []
                valid = False
            rule_results.append({'rule_id': rule, 'valid': valid, 'layer': 'program' if checked else 'uncheckable',
                                 'applicable': bool(checked), 'coverage': len(checked),
                                 'violations': violations,
                                 'reason': None if checked else 'no rule-specific check was emitted by Composer'})
            counterexamples.extend(violations)
    else:
        for rule in task['rules']:
            rule_results.append({'rule_id': rule, 'valid': False, 'layer': 'uncheckable',
                                 'applicable': False, 'coverage': 0,
                                 'reason': 'task must provide a Composer Plan for executable verification'})
    if task['task_type'] == 'local_edit':
        parent = task['input'].get('score')
        if parent is None:
            complete = False
        else:
            before = {e['id']: e for voice in parent.get('voices', []) for e in voice}
            after = {e['id']: e for voice in score['voices'] for e in voice}
            locked = set(task.get('locked_event_ids', []))
            changed = [eid for eid in locked if eid not in after or before.get(eid) != after.get(eid)]
            if changed:
                complete = False
                counterexamples.append({'kind': 'locked_event_modified', 'event_ids': sorted(changed)})
            window = task.get('writable_window') or {}
            if window and parent is not None and not _outside_window_changes(parent, score, window):
                complete = False
                counterexamples.append({'kind': 'outside_writable_window'})
    accepted = complete and all(x['valid'] for x in rule_results)
    soft_terms = copy.deepcopy(report.get('terms', [])) if plan is not None and task.get('harmony') else []
    exact_cost = report.get('exact_cost', [0, 1]) if plan is not None and task.get('harmony') else [0, 1]
    soft_cost = float(Fraction(*exact_cost))
    return ScoreResult(task['task_id'], True, complete, 'passed' if accepted else 'failed',
                       1.0 if accepted else 0.0, rule_results, soft_cost, soft_terms,
                       {'declared': len(task['rules']), 'checked': sum(x['layer'] == 'program' and x['applicable'] for x in rule_results),
                        'uncheckable': [x['rule_id'] for x in rule_results if x['layer'] == 'uncheckable']},
                       projection, counterexamples, certificate, audit, digest(score))


def _outside_window_changes(parent: dict, score: dict, window: dict) -> bool:
    start, end = window.get('start'), window.get('end')
    if not isinstance(start, (int, float)) or not isinstance(end, (int, float)) or start > end:
        return False

    def locate(value):
        events = {}
        for voice_index, voice in enumerate(value['voices']):
            cursor = Fraction(0)
            for event in voice:
                finish = cursor + Fraction(*event['duration'])
                events[event['id']] = (voice_index, cursor, finish, event)
                cursor = finish
        return events

    before, after = locate(parent), locate(score)
    for event_id in before.keys() | after.keys():
        old, new = before.get(event_id), after.get(event_id)
        if old == new:
            continue
        position, finish = (new or old)[1:3]
        if position < Fraction(str(start)) or finish > Fraction(str(end)):
            return False
    return True


class Benchmark:
    def __init__(self, tasks: list[dict], profile: dict):
        self.tasks = copy.deepcopy(tasks)
        self.profile = copy.deepcopy(profile)
        self.by_id = {task['task_id']: task for task in self.tasks}
        if len(self.by_id) != len(self.tasks):
            raise BenchmarkError('duplicate task_id')
        validate_corpus(self.tasks)

    def score(self, task_id: str, candidate: Any, input_format: str = 'json') -> ScoreResult:
        if task_id not in self.by_id:
            raise BenchmarkError(f'unknown task_id: {task_id}')
        return audit_candidate(self.by_id[task_id], candidate, input_format=input_format)

    def run(self, task_id: str, adapter, *, output_dir: str | Path, budget: dict) -> dict:
        task = self.by_id[task_id]
        if task['split'] == 'test':
            raise BenchmarkError('test tasks are only accessible through FrozenTestExecutor')
        started = time.time()
        request = {'task_id': task_id, 'task_version': task['version'], 'input': task['input'], 'budget': budget}
        attempts, response = [], None
        for attempt in range(max(1, int(budget.get('max_retries', 0)) + 1)):
            try:
                response = adapter.generate(request)
                attempts.append({'attempt': attempt + 1, 'status': 'returned', 'response_hash': digest(response)})
                break
            except Exception as error:
                attempts.append({'attempt': attempt + 1, 'status': 'adapter_error', 'error': str(error)})
        record = {'schema': 'musiclib.benchmark.run', 'version': 1, 'run_id': str(uuid.uuid4()),
                  'task_id': task_id,
                  'task_version': task['version'], 'split': task['split'], 'request': request,
                  'response': response, 'response_hash': digest(response) if response is not None else None,
                  'attempts': attempts, 'adapter': adapter.metadata(), 'budget': budget,
                  'elapsed_seconds': time.time() - started}
        if response is not None:
            record['score'] = self.score(task_id, response, budget.get('format', 'json')).to_dict()
        destination = Path(output_dir) / f'{task_id}-{(record["response_hash"] or "failure")[:12]}.json'
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        return record


class CallableAdapter:
    """Adapter for a user-supplied model callable with immutable run metadata."""
    def __init__(self, generate, *, name: str, model_version: str, configuration: dict):
        if not callable(generate) or not name or not model_version:
            raise BenchmarkError('adapter requires callable, name and immutable model_version')
        self._generate = generate
        self._metadata = {'name': name, 'model_version': model_version,
                          'configuration': copy.deepcopy(configuration),
                          'configuration_hash': digest(configuration)}

    def generate(self, request: dict):
        return self._generate(copy.deepcopy(request))

    def metadata(self) -> dict:
        return copy.deepcopy(self._metadata)


class CommandAdapter:
    """JSON-over-stdin local model adapter with a fixed command and timeout."""
    def __init__(self, command: list[str], *, name: str, model_version: str,
                 configuration: dict, timeout_seconds: float):
        if not command or timeout_seconds <= 0:
            raise BenchmarkError('command adapter requires command and positive timeout')
        self.command = list(command)
        self.timeout_seconds = timeout_seconds
        self._metadata = {'name': name, 'model_version': model_version,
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
        except (json.JSONDecodeError, UnicodeDecodeError) as error:
            raise BenchmarkError(f'command adapter returned invalid JSON: {error}') from error

    def metadata(self) -> dict:
        return copy.deepcopy(self._metadata)


class FrozenTestExecutor:
    """Runs frozen test submissions and returns aggregate scores only."""
    def __init__(self, benchmark: Benchmark, *, frozen_manifest: dict):
        if not frozen_manifest.get('model_hash') or not frozen_manifest.get('configuration_hash'):
            raise BenchmarkError('frozen test requires model and inference configuration hashes')
        self.benchmark = benchmark
        self.manifest = copy.deepcopy(frozen_manifest)
        self.task_ids = tuple(task['task_id'] for task in benchmark.tasks if task['split'] == 'test')
        if not self.task_ids:
            raise BenchmarkError('frozen test set is empty')
        self.submissions = 0

    def run(self, adapter, *, output_dir: str | Path, budget: dict) -> dict:
        if self.submissions >= int(budget.get('submission_limit', 1)):
            raise BenchmarkError('hidden test submission limit reached')
        if adapter.metadata().get('configuration_hash') != self.manifest['configuration_hash']:
            raise BenchmarkError('adapter configuration differs from the frozen manifest')
        self.submissions += 1
        results, audit_records = [], []
        for task_id in self.task_ids:
            task = self.benchmark.by_id[task_id]
            request = {'task_id': task_id, 'task_version': task['version'], 'input': task['input'],
                       'budget': {**budget, 'purpose': 'frozen_test'}}
            started = time.time()
            try:
                response = adapter.generate(request)
                result = self.benchmark.score(task_id, response, budget.get('format', 'json'))
                score_data = result.to_dict()
            except Exception as error:
                response = {'error': str(error)}
                score_data = {'status': 'adapter_error', 'reward': 0.0}
            record = {'task_id': task_id, 'request': request, 'response': response,
                      'response_hash': digest(response), 'score': score_data,
                      'elapsed_seconds': time.time() - started}
            audit_records.append(record)
            results.append(float(score_data.get('reward', 0.0)))
        audit_path = Path(output_dir) / f'hidden-test-{self.submissions}.json'
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        audit_path.write_text(json.dumps({'manifest': self.manifest, 'adapter': adapter.metadata(),
                                          'records': audit_records}, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
        return {'submission': self.submissions, 'n': len(results),
                'successes': sum(value == 1 for value in results),
                'success_rate': sum(results) / len(results), 'audit_file': str(audit_path)}


def validate_corpus(tasks: list[dict]) -> dict:
    groups: dict[str, set[str]] = defaultdict(set)
    domains, ids = set(), set()
    normalized: dict[str, list[tuple[str, dict]]] = defaultdict(list)
    for task in tasks:
        _required(task, ('task_id', 'source_group', 'split', 'domain', 'rules', 'input', 'license_id'), 'task')
        if task['split'] not in SPLITS:
            raise BenchmarkError(f"invalid split: {task['split']}")
        if task['task_id'] in ids:
            raise BenchmarkError(f"duplicate task_id: {task['task_id']}")
        ids.add(task['task_id'])
        groups[task['source_group']].add(task['split'])
        domains.add(task['domain'])
        score = task['input'].get('score')
        if score:
            normalized[digest(score)].append((task['task_id'], score))
    leakage = {group: sorted(splits) for group, splits in groups.items() if len(splits) > 1}
    if leakage:
        raise BenchmarkError(f'source group crosses splits: {leakage}')
    if len(domains) < 3:
        raise BenchmarkError('corpus must cover at least three declared domains')
    near_duplicates = []
    items = [(task_id, score) for values in normalized.values() for task_id, score in values]
    for index, (left_id, left) in enumerate(items):
        for right_id, right in items[index + 1:]:
            if _similarity(left, right) >= 0.9:
                near_duplicates.append([left_id, right_id])
    if near_duplicates:
        raise BenchmarkError(f'cross-task exact/near duplicates require manual grouping: {near_duplicates[:20]}')
    licenses = sorted({task['license_id'] for task in tasks})
    return {'tasks': len(tasks), 'domains': sorted(domains), 'licenses': licenses,
            'source_groups': len(groups), 'near_duplicate_pairs': near_duplicates}


def _similarity(left: dict, right: dict) -> float:
    def events(score):
        return [[(canonical(event.get('pitch')), canonical(event.get('duration')))
                 for event in voice] for voice in score.get('voices', [])]
    a, b = events(left), events(right)
    if not a or not b:
        return float(a == b)
    width = max(sum(map(len, a)), sum(map(len, b)))
    matches = sum(x == y for left_voice, right_voice in zip(a, b)
                  for x, y in zip(left_voice, right_voice))
    return matches / max(1, width)


def make_sft(task: dict, candidates: list[dict]) -> list[dict]:
    if task['split'] != 'train':
        raise BenchmarkError('SFT export accepts train tasks only')
    rows = []
    for candidate in candidates:
        result = audit_candidate(task, candidate)
        if result.reward:
            rows.append({'task_id': task['task_id'], 'input': task['input'],
                         'target': candidate.get('score', candidate), 'source_group': task['source_group'],
                         'rule_version': task['version'], 'evidence': result.to_dict()})
    return rows


def make_preferences(task: dict, left: dict, right: dict, *, soft_preferences: dict | None = None) -> dict | None:
    if task['split'] != 'train':
        raise BenchmarkError('preference export accepts train tasks only')
    a, b = audit_candidate(task, left), audit_candidate(task, right)
    if a.reward == b.reward == 0:
        return None
    if a.reward == b.reward and a.soft_cost == b.soft_cost:
        return None
    choose_left = a.reward > b.reward or (a.reward == b.reward == 1 and a.soft_cost < b.soft_cost)
    chosen, rejected = (left, right) if choose_left else (right, left)
    losing = b if choose_left else a
    return {'task_id': task['task_id'], 'chosen': chosen, 'rejected': rejected,
            'difference_rules': [x['rule_id'] for x in losing.rule_results if not x['valid']],
            'soft_preferences': soft_preferences or {},
            'soft_cost': {'chosen': min(a.soft_cost, b.soft_cost), 'rejected': max(a.soft_cost, b.soft_cost)},
            'rule_version': task['version']}


def batch_reward(benchmark: Benchmark, rows: list[dict]) -> list[dict]:
    rewards = []
    for row in rows:
        task = benchmark.by_id.get(row.get('task_id'))
        if task is None or task['split'] != 'train':
            raise BenchmarkError('batch reward accepts train task IDs only')
        score = benchmark.score(task['task_id'], row.get('output'), row.get('format', 'json'))
        rewards.append({'task_id': task['task_id'], 'candidate_id': row.get('candidate_id'),
                        'parseable': score.parseable, 'complete': score.complete,
                        'rule_results': score.rule_results, 'violations': score.counterexamples,
                        'soft_cost': score.soft_cost, 'reward': score.reward, 'evidence': score.to_dict()})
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
        rng, result = random.Random(self.seed), [start_pitch]
        vocabulary = set(allowed or range(48, 85))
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

    def save(self, path: str | Path) -> None:
        payload = {'schema': 'musiclib.benchmark.symbolic-markov', 'version': 1,
                   'seed': self.seed, 'training_hash': self.training_hash, 'examples': self.examples,
                   'starts': {str(k): v for k, v in self.starts.items()},
                   'transitions': {f'{k[0]}:{k[1]}': dict(v) for k, v in self.transitions.items()}}
        Path(path).write_text(json.dumps(payload, indent=2) + '\n', encoding='utf-8')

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
                           'mean': encoder.mean_.tolist()})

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
        'embedding': {'encoder': '12-bin pitch-interval histogram', 'training_hash': encoder_hash,
                      'training_examples': len(training_sequences), 'fit_split': 'train', 'frozen': True,
                      'license': 'MIT (Musiclib implementation)', 'n_generated': len(sequences), 'n_reference': len(reference)},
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
