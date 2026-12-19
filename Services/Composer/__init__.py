"""Public Python SDK for Musiclib Composer."""

from .composer import (
    arrange,
    build_score,
    compare,
    compose,
    current,
    empty_spec,
    explain,
    fix_voice,
    exchange,
    export_score,
    generate,
    new_project,
    parallel_perfect_rule,
    read_project,
    rewrite,
    rewrite_with_transform,
    search_domain,
    select,
    transform_score,
    verify,
    write_project,
)

from .generator_plan import (
    Plan, Note, Rest, Relative, Grammar, seq, sim, repeat, transform, extract_pattern,
    harmony_at, in_scale, bass_on_root, final_degree, chord_tone_on_downbeat,
    melodic_motion, learn_style,
)
from .generator_harmony import Chord, section_cadence, suspension
from .generator_plan import resolve_pattern
from .generator_structure import diverse_candidates, first_species_rows
from .repertoire import all_interval_rows
from .ensemble import Draft, assign_players, expand_ensemble, keyboard_reduction
from .performance_midi import performance_midi
from .weighted_accompaniment import weighted_accompaniment
from .voicing import VoicingResult, solve as optimize_voicing, voicing_options
from .spelling import enharmonic
from .rhythm_optimization import optimize_rhythm, solve_rhythm
from .melody_harmony import harmonise, harmonised_plans
from .microtonal import partch_certificate, partch_progression, partch_project, render_partch, rewrite_partch, verify_partch
from .lsystem import Motif, apply_motifs, harmonize_motifs, parallel_rewrite
from .canon import Canon, CanonResult, solve as solve_canon
from .budget_search import interval_series, optimize_sequence, search_sequence
from .string_fingering import string_fingering
from .enclosure import enclose
from .generator_rules import music_rule
from .generator import Problem, Result, Realization, compile_plan, solve, reopen, restore_selection, candidate_function
from .generator_check import verify_plan, recheck, performance_clock, windows
from .section_search import SectionResult, SectionState, solve_sections
from .generator_proof import generator_certificate, audit_generator, check_coverage, evidence_coverage

__all__ = [
    'Plan', 'Note', 'Rest', 'Relative', 'Grammar', 'seq', 'sim', 'repeat', 'transform',
    'extract_pattern', 'resolve_pattern', 'all_interval_rows', 'first_species_rows', 'harmony_at', 'in_scale', 'bass_on_root', 'final_degree',
    'chord_tone_on_downbeat', 'melodic_motion', 'learn_style', 'Problem', 'Result',
    'Draft', 'SectionResult', 'SectionState', 'solve_sections',
    'Realization', 'compile_plan', 'solve', 'reopen', 'restore_selection', 'candidate_function', 'diverse_candidates', 'verify_plan',
    'recheck', 'performance_clock', 'windows', 'generator_certificate', 'audit_generator',
    'check_coverage', 'evidence_coverage', 'music_rule', 'Chord', 'section_cadence', 'suspension', 'assign_players', 'expand_ensemble', 'weighted_accompaniment',
    'VoicingResult', 'optimize_voicing', 'voicing_options', 'enharmonic', 'optimize_rhythm', 'solve_rhythm',
    'harmonise', 'harmonised_plans', 'partch_progression', 'partch_project', 'verify_partch', 'render_partch',
    'partch_certificate', 'rewrite_partch', 'keyboard_reduction', 'performance_midi',
    'Motif', 'apply_motifs', 'harmonize_motifs', 'parallel_rewrite',
    'Canon', 'CanonResult', 'solve_canon', 'interval_series', 'search_sequence', 'optimize_sequence', 'string_fingering', 'enclose',
    "arrange",
    "build_score",
    "compare",
    "compose",
    "current",
    "empty_spec",
    "explain",
    "exchange",
    "export_score",
    "fix_voice",
    "generate",
    "new_project",
    "parallel_perfect_rule",
    "read_project",
    "rewrite",
    "rewrite_with_transform",
    "search_domain",
    "select",
    "transform_score",
    "verify",
    "write_project",
]
