"""Reproducible baselines for task candidate generation."""

from __future__ import annotations

import copy
import hashlib
import random
from fractions import Fraction
from pathlib import Path

from .benchmark import (BenchmarkError, CallableAdapter, SymbolicMarkovModel, _beat, _inside_window,
                        _locate, _normalize_score, _task_context, audit_candidate)
from Services.Composer.composer import _midi_pitch, _pitch_from_midi
from Services.Composer.generator import solve
from Services.Composer.generator_plan import Plan, pair
from Services.Composer.generator_proof import generator_certificate


def _writable(task, score, parent):
    protected = set(task.get('locked_event_ids', []))
    if task['task_type'] == 'continuation':
        protected.update(_locate(parent))
    return {eid for eid, (_, start, end, _) in _locate(score).items()
            if eid not in protected and _inside_window(start, end, task.get('writable_window'))}


def _layout(task):
    plan, parent = _task_context(task)
    data, inputs = plan.data, task['input']
    domain = inputs.get('allowed_pitches')
    if domain is None:
        domain = [list(range(data['parts'][name][0], data['parts'][name][1] + 1)) for name in data['names']]
    if len(domain) != len(data['names']) or not all(domain):
        raise BenchmarkError('invalid voice domains')
    end = _beat(data['width']) * data['bars']
    durations = inputs.get('durations')
    if durations is None:
        durations = [[1, 1]] * int(end)
        if end % 1:
            durations.append(pair(end % 1))
    if not durations or any(_beat(d) <= 0 for d in durations):
        raise BenchmarkError('invalid rhythm')
    voices = []
    for vi, pitches in enumerate(domain):
        line = copy.deepcopy(parent['voices'][vi]) if parent else []
        cursor = sum((_beat(e['duration']) for e in line), Fraction(0))
        total = sum(_beat(d) for d in durations)
        position = cursor if total == end - cursor else Fraction(0)
        if cursor < end and position + total != end:
            raise BenchmarkError('rhythm must cover the plan or the remaining continuation')
        for duration in durations:
            position += _beat(duration)
            if position > cursor:
                line.append({'pitch': _pitch_from_midi(pitches[0]), 'duration': pair(position - cursor)})
                cursor = position
        voices.append(line)
    score = _normalize_score({'version': 1, 'voices': voices})
    return plan, domain, score, _writable(task, score, parent)


def composer_candidate(task: dict) -> dict:
    plan, domains, score, writable = _layout(task)
    data = plan.data
    if 'track' in data:
        for span, symbol in zip(data['track'], task['harmony'], strict=True):
            span['choices'] = [symbol]
    else:
        data['controls'].append({'kind': 'harmony_at', 'bars': list(range(data['bars'])),
                                 'values': task['harmony']})
    if any(task['input'].get(key) is not None for key in ('score', 'durations', 'allowed_pitches')):
        for name, voice, pitches in zip(data['names'], score['voices'], domains, strict=True):
            line = []
            for event in voice:
                item = {'id': event['id'], 'rest': event['pitch'] is None, 'duration': event['duration']}
                if event['id'] not in writable or item['rest']:
                    item.update(pitch=event['pitch'], fixed=event)
                else:
                    item['domain'] = pitches
                line.append(item)
            data['lines'][name] = line
            data['rhythms'].pop(name, None)
    result = solve(Plan.restore(data), max_solutions=1)
    if not result.feasible or not result.candidates:
        raise BenchmarkError('Composer found no feasible candidate within its configured search')
    chosen = result.candidates[0]
    certificate = generator_certificate(plan, chosen.score, task['harmony'])
    if certificate['program'] != 'passed':
        raise BenchmarkError('Composer candidate violates the original task plan')
    return {'score': chosen.score, 'harmony': task['harmony'], 'generator_certificate': certificate}


def markov_adapter(checkpoint: str | Path, configuration: dict) -> CallableAdapter:
    model = SymbolicMarkovModel.load(checkpoint)
    if model.seed != configuration['seed']:
        raise BenchmarkError('checkpoint seed differs from frozen configuration')

    def generate(request):
        _, domains, score, writable = _layout(request)
        for voice, pitches in zip(score['voices'], domains, strict=True):
            first = max(sorted(pitches), key=lambda pitch: model.starts[pitch])
            previous, index = None, 0
            while index < len(voice):
                event = voice[index]
                if event['id'] not in writable or event['pitch'] is None:
                    previous = _midi_pitch(event['pitch']) if event['pitch'] is not None else None
                    index += 1
                    continue
                start = index
                while index < len(voice) and voice[index]['id'] in writable and voice[index]['pitch'] is not None:
                    index += 1
                conditioned = previous in pitches
                notes = model.generate(index - start + int(conditioned),
                                       start_pitch=previous if conditioned else first, allowed=pitches)
                for item, pitch in zip(voice[start:index], notes[int(conditioned):], strict=True):
                    item['pitch'] = _pitch_from_midi(pitch)
        return {'score': score}

    return CallableAdapter(generate, name='symbolic-markov', model_version='1',
                           model_hash=hashlib.sha256(Path(checkpoint).read_bytes()).hexdigest(),
                           configuration=configuration)


def random_domain_candidate(task: dict, *, seed: int = 0) -> dict:
    _, domains, score, writable = _layout(task)
    rng = random.Random(seed)
    for voice, pitches in zip(score['voices'], domains, strict=True):
        for event in voice:
            if event['id'] in writable and event['pitch'] is not None:
                event['pitch'] = _pitch_from_midi(rng.choice(pitches))
    return {'score': score, 'seed': seed}


def random_legal_candidate(task: dict, *, attempts: int = 1000, seed: int = 0) -> dict:
    if attempts < 1:
        raise BenchmarkError('attempts must be positive')
    for offset in range(attempts):
        candidate = random_domain_candidate(task, seed=seed + offset)
        if audit_candidate(task, candidate).reward == 1.0:
            candidate['baseline'] = 'random-domain-legal'
            candidate['attempts'] = offset + 1
            return candidate
    raise BenchmarkError(f'no legal random candidate found within {attempts} attempts')


def violating_candidate(task: dict, candidate: dict) -> dict:
    plan, parent = _task_context(task)
    broken = copy.deepcopy(candidate)
    score = broken.get('score', broken)
    if not score.get('voices'):
        raise BenchmarkError('negative baseline requires a nonempty candidate')
    writable = _writable(task, _normalize_score(score), parent)
    data = plan.data
    for name, voice in zip(data['names'], score['voices'], strict=True):
        lower, upper = data['parts'][name]
        key = lower - 1 if lower > 0 else upper + 1
        if key > 127:
            continue
        for event in voice:
            if event['id'] in writable and event['pitch'] is not None:
                event['pitch'] = _pitch_from_midi(key)
                broken.pop('generator_certificate', None)
                broken['baseline'] = 'out-of-range-negative'
                return broken
    raise BenchmarkError('negative baseline requires a writable note with a bounded range')


def filtered_candidate(task: dict, candidates: list[dict]) -> dict:
    for candidate in candidates:
        if audit_candidate(task, candidate).reward == 1.0:
            return candidate
    raise BenchmarkError('no candidate passed all checked task constraints')
