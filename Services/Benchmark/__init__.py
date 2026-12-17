"""Musiclib Benchmark SDK."""

from .baselines import (composer_candidate, filtered_candidate, markov_adapter, random_domain_candidate,
                       random_legal_candidate, violating_candidate)
from .benchmark import (
    Benchmark, BenchmarkError, ScoreResult, CallableAdapter, CommandAdapter, add_composer_rule, audit_candidate, make_task,
    validate_corpus, training_manifest, make_sft, make_preferences, batch_reward,
    load_frozen_test_executor, replay_test_audit,
    SymbolicMarkovModel, evaluate_pair, score_distribution,
)

__all__ = [
    'composer_candidate', 'filtered_candidate', 'markov_adapter', 'random_domain_candidate', 'random_legal_candidate', 'violating_candidate',
    'Benchmark', 'BenchmarkError', 'ScoreResult', 'CallableAdapter', 'CommandAdapter', 'add_composer_rule', 'audit_candidate', 'make_task',
    'validate_corpus', 'training_manifest', 'make_sft', 'make_preferences', 'batch_reward',
    'load_frozen_test_executor', 'replay_test_audit',
    'SymbolicMarkovModel', 'evaluate_pair', 'score_distribution',
]
