import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from Services.Composer import (Note, Plan, bass_on_root, build_score, evidence_coverage, music_rule,
                               parallel_perfect_rule, solve, write_project)
from examples.composer_rule_matrix import catalog, rule_matrix


class RuleMatrix(unittest.TestCase):
    def setUp(self):
        self.plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'hi': (60, 74), 'bass': (45, 59)})

    def test_catalog(self):
        rows = catalog()
        self.assertEqual({r['package'] for r in rows.values()}, {'U1', 'U2', 'U3', 'U4', 'U5'})
        for name, row in rows.items():
            for key in ('parameters', 'basis', 'requires', 'search', 'extraction', 'support'):
                self.assertTrue(row[key], (name, key))
        for kind in ('material', 'rhythm', 'edit_lock'):
            self.assertEqual(rows[kind]['support'], 'certificate')
        for kind in ('edit_harmony', 'string_fingering_search', 'sustain_pedal', 'production_expansion'):
            self.assertEqual(rows[kind]['support'], 'python_only')
        self.assertEqual(rows['domain_optimality']['support'], 'uncovered')

    def test_no_formal_rules(self):
        report = rule_matrix(self.plan, build_score([[60, 62], [48, 48]]), ['I'])
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertIn(dict(reason='no_formal_rules'), report['missing'])
        self.assertEqual(report['rows']['motive']['checks'], [])
        self.assertEqual(report['rows']['motive']['program'], 'not_reported')
        self.assertEqual(report['rows']['range']['scope'], ['projected'])
        self.assertEqual(report['rows']['domain_optimality']['scope'], ['uncovered'])
        self.assertEqual(report['rows']['performance']['scope'], ['python_only'])
        self.assertFalse(report['unlinked_declarations'])

    def test_hard_and_soft(self):
        moving = build_score([[60, 62], [48, 50]])
        rule = parallel_perfect_rule('chorale')
        for plan, compliance, cost in [(self.plan.require(rule), 'failed', [0, 1]),
                                       (self.plan.prefer(rule, Fraction(2, 3)), 'passed', [2, 3])]:
            report = rule_matrix(plan, moving, ['I'])
            check, = report['rows']['parallel-perfect']['checks']
            self.assertEqual((check['truth'], check['violations'], check['cost']), (False, 1, cost))
            self.assertEqual((report['compliance'], check['audit']), (compliance, 'pending'))
            self.assertIsNone(check.get('axioms'))
            self.assertEqual(check['declaration'], 'pair_1_0_checked')
        empty = rule_matrix(self.plan.require(rule), build_score([[60, None], [48, 50]]), ['I'])
        row = empty['rows']['parallel-perfect']
        self.assertEqual(row['program'], 'incomplete')
        self.assertIsNone(row['checks'][0]['truth'])
        self.assertIsNone(row['checks'][0]['cost'])
        self.assertEqual(empty['missing'][0]['reason'], 'no_applicable_events')

    def test_same_kind_keeps_instance_parameters_and_score_failures(self):
        plan = self.plan.require(music_rule('first', 'pitch', 'hi', allowed=[60, 62]))
        plan = plan.require(music_rule('second', 'pitch', 'hi', allowed=[60]))
        score = build_score([[60, 62], [48, 48]])
        report = rule_matrix(plan, score, ['I'])
        checks = report['rows']['pitch']['checks']
        self.assertEqual([r['truth'] for r in checks], [True, False])
        self.assertEqual(checks, evidence_coverage(plan, score, ['I'])['rules'])
        bad = rule_matrix(plan, build_score([[60, 75], [48, 48]]), ['I'])
        self.assertFalse(bad['rows']['range']['checks'][0]['truth'])
        self.assertNotEqual(bad['score_sha256'], report['score_sha256'])
        with self.assertRaisesRegex(ValueError, 'audit'):
            rule_matrix(plan, score, ['I'], audit=report)

    def test_ordinary_controls_link_declarations_and_projections(self):
        from Services.Composer import chord_tone_on_downbeat, final_degree, in_scale, melodic_motion

        plan = self.plan.require(in_scale('hi')).require(final_degree('hi', 1))
        plan = plan.require(chord_tone_on_downbeat('hi')).prefer(melodic_motion('hi'), Fraction(2, 3))
        report = rule_matrix(plan, build_score([[64, 60], [48, 48]]), ['I'])
        for key in ('unmapped_rules', 'unlinked_scope', 'unlinked_declarations', 'missing_controls'):
            self.assertEqual(report[key], [])
        for kind in ('motion', 'scale', 'downbeat', 'final'):
            row = report['rows'][kind]
            self.assertEqual((row['support'], row['program'], row['audit']), ('certificate', 'evaluated', 'pending'))
        self.assertEqual(report['rows']['motion']['checks'][0]['cost'], [8, 3])

    def test_harmony_and_orchestration(self):
        plan = self.plan.require(bass_on_root()).orchestrate({'hi': 'flute', 'bass': 'cello'}).polyphony()
        report = rule_matrix(plan, build_score([[64, 67], [48, 48]]), ['I'])
        self.assertFalse(report['unmapped_rules'] or report['unlinked_declarations'] or report['missing_controls'])
        for kind in ('root', 'actual_bass', 'chair', 'polyphony', 'form_length', 'range'):
            self.assertEqual(report['rows'][kind]['program'], 'evaluated')
            self.assertEqual(report['rows'][kind]['audit'], 'pending')
        self.assertEqual(len(report['rows']['chair']['checks']), 2)
        self.assertEqual(report['unlinked_scope'], [])
        self.assertIn('score', report['rows']['polyphony']['scope'])
        self.assertEqual(report['rows']['polyphony']['checks'][0]['rule']['parameters']['meter'], [2, 4])

    def test_material_and_edit_projections(self):
        from Services.Composer.test_material_evidence import revision

        plan = self.plan.line('hi', [Note(64), Note(67)]).rhythm_map('bass', [[[1, 1]]])
        material = rule_matrix(plan, build_score([[64, 67], [48, 48]]), ['I'])
        edit, score = revision()
        locked = rule_matrix(edit, score, ['I', 'I'])
        for report, kinds in [(material, ('material', 'rhythm')), (locked, ('edit_lock',))]:
            self.assertEqual(report['unlinked_declarations'], [])
            self.assertEqual(report['unlinked_scope'], [])
            for kind in kinds:
                self.assertEqual(report['rows'][kind]['program'], 'evaluated')
                self.assertTrue(report['rows'][kind]['checks'][0]['truth'])
        self.assertEqual(material['rows']['rhythm_boundaries']['scope'], ['projected'])
        self.assertEqual(locked['rows']['edit_event_identity']['scope'], ['projected'])

    def test_lyrics_and_saved_project(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'song': (60, 72)})
        plan = plan.line('song', [Note(60), Note(62)]).lyrics('song', [(0, '晨'), (1, '光')])
        result = solve(plan, max_solutions=1)
        candidate, = result.candidates
        report = rule_matrix(plan, candidate.score, candidate.harmony)
        self.assertEqual(report['rows']['lyric_text']['audit'], 'missing')
        self.assertEqual(report['rows']['lyric_onsets']['audit'], 'pending')
        self.assertEqual(report['compliance'], 'incomplete')
        with tempfile.TemporaryDirectory() as root:
            project = Path(root) / 'song.json'
            write_project(result.select(candidate).commit(), project)
            output = subprocess.check_output([sys.executable, '-m', 'examples.composer_rule_matrix', str(project)])
            self.assertEqual(json.loads(output), json.loads(json.dumps(report)))


if __name__ == '__main__':
    unittest.main()
