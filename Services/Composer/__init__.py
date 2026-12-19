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
from .ensemble import Draft, assign_players, expand_ensemble, keyboard_reduction
from .performance_midi import performance_midi
from .weighted_accompaniment import (accompaniment_style, realize_accompaniment, styled_accompaniment,
                                    weighted_accompaniment)
from .string_fingering import string_fingering
from .generator_rules import music_rule
from .exchange_evidence import exchange_evidence

from importlib import import_module
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .generator_structure import diverse_candidates, first_species_rows
    from .repertoire import all_interval_rows
    from .voicing import VoicingResult, solve as optimize_voicing, voicing_options
    from .spelling import enharmonic
    from .rhythm_optimization import optimize_rhythm, solve_rhythm
    from .melody_harmony import harmonise, harmonised_plans
    from .microtonal import partch_certificate, partch_progression, partch_project, render_partch, rewrite_partch, verify_partch
    from .lsystem import Motif, apply_motifs, harmonize_motifs, parallel_rewrite
    from .canon import Canon, CanonResult, solve as solve_canon
    from .budget_search import interval_series, optimize_sequence, search_sequence
    from .enclosure import enclose
    from .generator import Problem, Result, Realization, compile_plan, solve, reopen, restore_selection, candidate_function
    from .generator_check import verify_plan, recheck, performance_clock, windows
    from .section_search import SectionResult, SectionState, solve_sections
    from .generator_proof import generator_certificate, audit_generator, check_coverage, evidence_coverage


_LAZY = {name: module for module, names in {
    'generator_structure': ('diverse_candidates', 'first_species_rows'),
    'repertoire': ('all_interval_rows',),
    'voicing': ('VoicingResult', 'optimize_voicing', 'voicing_options'),
    'spelling': ('enharmonic',),
    'rhythm_optimization': ('optimize_rhythm', 'solve_rhythm'),
    'melody_harmony': ('harmonise', 'harmonised_plans'),
    'microtonal': ('partch_certificate', 'partch_progression', 'partch_project', 'render_partch', 'rewrite_partch', 'verify_partch'),
    'lsystem': ('Motif', 'apply_motifs', 'harmonize_motifs', 'parallel_rewrite'),
    'canon': ('Canon', 'CanonResult', 'solve_canon'),
    'budget_search': ('interval_series', 'optimize_sequence', 'search_sequence'),
    'enclosure': ('enclose',),
    'generator': ('Problem', 'Result', 'Realization', 'compile_plan', 'solve', 'reopen', 'restore_selection', 'candidate_function'),
    'generator_check': ('verify_plan', 'recheck', 'performance_clock', 'windows'),
    'section_search': ('SectionResult', 'SectionState', 'solve_sections'),
    'generator_proof': ('generator_certificate', 'audit_generator', 'check_coverage', 'evidence_coverage'),
}.items() for name in names}


def __getattr__(name: str):
    if name not in _LAZY:
        raise AttributeError(f'module {__name__!r} has no attribute {name!r}')
    module = import_module('.' + _LAZY[name], __name__)
    value = getattr(module, 'solve' if name in ('solve_canon', 'optimize_voicing') else name)
    globals()[name] = value
    return value


def __dir__():
    return sorted(set(globals()) | _LAZY.keys())


__all__ = [
    'Plan', 'Note', 'Rest', 'Relative', 'Grammar', 'seq', 'sim', 'repeat', 'transform',
    'extract_pattern', 'resolve_pattern', 'all_interval_rows', 'first_species_rows', 'harmony_at', 'in_scale', 'bass_on_root', 'final_degree',
    'chord_tone_on_downbeat', 'melodic_motion', 'learn_style', 'Problem', 'Result',
    'Draft', 'SectionResult', 'SectionState', 'solve_sections',
    'Realization', 'compile_plan', 'solve', 'reopen', 'restore_selection', 'candidate_function', 'diverse_candidates', 'verify_plan',
    'recheck', 'performance_clock', 'windows', 'generator_certificate', 'audit_generator',
    'check_coverage', 'evidence_coverage', 'exchange_evidence', 'music_rule', 'Chord', 'section_cadence', 'suspension', 'assign_players', 'expand_ensemble', 'weighted_accompaniment',
    'accompaniment_style', 'styled_accompaniment', 'realize_accompaniment',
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
