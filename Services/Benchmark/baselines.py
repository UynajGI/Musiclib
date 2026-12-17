"""Reproducible baselines for task candidate generation."""

from __future__ import annotations

import hashlib
import random
from fractions import Fraction
from pathlib import Path

from .benchmark import BenchmarkError, CallableAdapter, SymbolicMarkovModel, audit_candidate
from Services.Composer.composer import build_score
from Services.Composer.generator import solve
from Services.Composer.generator_plan import Plan
from Services.Composer.generator_proof import generator_certificate


def composer_candidate(task: dict) -> dict:
    plan_data = task['input'].get('plan')
    plan = plan_data if isinstance(plan_data, Plan) else Plan.restore(plan_data)
    result = solve(plan, max_solutions=1)
    if not result.feasible or not result.candidates:
        raise BenchmarkError('Composer found no feasible candidate within its configured search')
    chosen = result.candidates[0]
    return {'score': chosen.score, 'harmony': chosen.harmony,
            'generator_certificate': generator_certificate(plan, chosen.score, chosen.harmony)}


def _layout(inputs):
    plan = inputs['plan']
    domain = inputs.get('allowed_pitches')
    if domain is None:
        domain = [list(range(plan['parts'][name][0], plan['parts'][name][1] + 1)) for name in plan['names']]
    durations = inputs.get('durations')
    if durations is None:
        beats = Fraction(*plan['width']) * plan['bars']
        durations = [[1, 1] for _ in range(int(beats))]
        tail = beats % 1
        if tail:
            durations.append([tail.numerator, tail.denominator])
    if not domain or not durations or len(domain) != len(plan['names']) or not all(domain):
        raise BenchmarkError('invalid voice domains or rhythm')
    return domain, durations


def markov_adapter(checkpoint: str | Path, configuration: dict) -> CallableAdapter:
    model = SymbolicMarkovModel.load(checkpoint)
    if model.seed != configuration['seed']:
        raise BenchmarkError('checkpoint seed differs from frozen configuration')

    def generate(request):
        domain, durations = _layout(request['input'])
        voices = []
        for pitches in domain:
            start = max(sorted(pitches), key=lambda pitch: model.starts[pitch])
            notes = model.generate(len(durations), start_pitch=start, allowed=pitches)
            voices.append([{'pitch': pitch, 'duration': duration} for pitch, duration in zip(notes, durations)])
        return {'score': build_score(voices)}

    return CallableAdapter(generate, name='symbolic-markov', model_version='1',
                           model_hash=hashlib.sha256(Path(checkpoint).read_bytes()).hexdigest(),
                           configuration=configuration)


def random_domain_candidate(task: dict, *, seed: int = 0) -> dict:
    domain, durations = _layout(task['input'])
    rng, voices = random.Random(seed), []
    for pitches in domain:
        if not isinstance(pitches, list) or not pitches:
            raise BenchmarkError('each voice needs a nonempty pitch domain')
        voices.append([{'pitch': rng.choice(pitches), 'duration': duration} for duration in durations])
    return {'score': build_score(voices), 'seed': seed}


def random_legal_candidate(task: dict, *, attempts: int = 1000, seed: int = 0) -> dict:
    """Sample random task-domain candidates until the independent rules accept one."""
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
    """Produce a controlled negative baseline by injecting an out-of-range pitch."""
    import copy
    broken = copy.deepcopy(candidate)
    score = broken.get('score', broken)
    plan_data = task['input'].get('plan')
    plan = plan_data if isinstance(plan_data, Plan) else Plan.restore(plan_data)
    if not score.get('voices') or not score['voices'][0]:
        raise BenchmarkError('negative baseline requires a nonempty candidate')
    lower, upper = plan.data['parts'][plan.data['names'][0]]
    key = lower - 1 if lower > 0 else upper + 1
    if not 0 <= key <= 127:
        raise BenchmarkError('full MIDI range leaves no out-of-range pitch for the negative baseline')
    from Services.Composer.composer import _pitch_from_midi
    score['voices'][0][0]['pitch'] = _pitch_from_midi(key)
    broken['baseline'] = 'out-of-range-negative'
    return broken


def filtered_candidate(task: dict, candidates: list[dict]) -> dict:
    """Return the first candidate accepted by the same independent scorer."""
    for candidate in candidates:
        result = audit_candidate(task, candidate)
        if result.reward == 1.0:
            return candidate
    raise BenchmarkError('no candidate passed all checked task constraints')
