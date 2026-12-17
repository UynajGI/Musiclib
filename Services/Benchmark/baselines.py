"""Reproducible baselines for task candidate generation."""

from __future__ import annotations

import random
from Services.Benchmark.benchmark import BenchmarkError, audit_candidate
from Services.Composer.composer import build_score, solve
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


def random_domain_candidate(task: dict, *, seed: int = 0) -> dict:
    """Sample pitches from task-declared domains; never reads target material."""
    domain = task['input'].get('allowed_pitches')
    durations = task['input'].get('durations')
    if not isinstance(domain, list) or not domain or not isinstance(durations, list) or not durations:
        raise BenchmarkError('task input must declare allowed_pitches and durations for random baseline')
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
