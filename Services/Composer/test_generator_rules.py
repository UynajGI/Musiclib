from copy import deepcopy
from fractions import Fraction
import os
from pathlib import Path
import tempfile
import unittest
import zipfile

from Services.Composer import (
    Note, Plan, Rest, audit_generator, build_score, check_coverage, current, evidence_coverage,
    generator_certificate, music_rule, parallel_perfect_rule, recheck, release, solve, verify, verify_plan,
)
from Services.Composer import acceptance, composer as c, generator_proof


def mixed_plan():
    rules = [music_rule('steps', 'melodic', 'hi', allowed=[-2, -1, 1, 2], weight=Fraction(1, 3)),
             parallel_perfect_rule('palestrina'),
             music_rule('jumps', 'leap-recovery', 'hi', section='B'),
             music_rule('mode', 'pitch', 'hi', allowed=[0, 5, 7], modulo_octave=True),
             music_rule('space', 'vertical', 'hi', 'lo', allowed=[12, 17, 19])]
    plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 2)],
                parts={'hi': (60, 71), 'lo': (45, 60)}, rules=rules)
    return plan.line('hi', [Note(60), Note(67), Note([65, 66, 67])]).line('lo', [Note(48)] * 3)


def formal_audit_cases():
    rules = [music_rule('pc', 'pitch', 'x', allowed=[5], modulo_octave=True, section='B'),
             music_rule('up', 'melodic', 'x', allowed=[5], section='B'),
             music_rule('gap', 'vertical', 'x', 'held', allowed=[10], modulo_octave=True, section='B'),
             music_rule('voicing', 'sonority', 'held', 'x', 'y', allowed=[(67, 65, 67)], section='B'),
             music_rule('recover', 'leap-recovery', 'x', section='B')]
    plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1), ('C', 1)],
                parts={'x': (60, 67), 'y': (60, 67), 'held': (60, 67)}, rules=rules)
    score = build_score([[60, 65, 64], [60, 67, 67],
                         [dict(pitch=67, duration=[3, 2]), dict(pitch=None, duration=[1, 2]), 67]])
    changed = deepcopy(score)
    changed['voices'][0][1]['pitch'] = deepcopy(score['voices'][1][1]['pitch'])
    soft = [dict(r, section=None, severity='soft', weight=[2, 7]) for r in rules]
    repeated = build_score([[60, 67, 60], [60, 67, 67], [67, 67, 67]])
    harmony = ['I'] * 3
    return {'boundary': (plan, score, harmony), 'one_note': (plan, changed, harmony),
            'weighted': (Plan.restore(dict(plan.data, rules=soft)), repeated, harmony)}


class FormalEvidence(unittest.TestCase):
    def test_section_boundary_and_single_note_change(self):
        for label, args in formal_audit_cases().items():
            if label == 'weighted':
                continue
            passed = label == 'boundary'
            summary = evidence_coverage(*args)
            self.assertEqual(summary['compliance'], 'passed' if passed else 'failed')
            self.assertEqual(summary['missing'], [])
            x, y, held = args[1]['voices']
            events = [[x[1]], x[:2], [x[1], held[0]], [held[0], x[1], y[1]], x]
            for i, (rule, row, notes) in enumerate(zip(args[0].data['rules'], summary['rules'], events, strict=True)):
                with self.subTest(case=label, rule=rule['kind']):
                    self.assertEqual(row['rule'], rule)
                    self.assertEqual(row['declaration'], f'rule_{i}_checked')
                    self.assertEqual(row['instances'], [dict(start=[1, 1], events=[n['id'] for n in notes], valid=passed)])
                    self.assertEqual((row['count'], row['violations'], row['truth'], row['cost']),
                                     (1, int(not passed), passed, [0, 1]))

    def test_one_parameter_at_a_time(self):
        plan, score, harmony = formal_audit_cases()['boundary']
        changes = [dict(modulo_octave=False), dict(allowed=[-5]), dict(parts=['held', 'x']),
                   dict(allowed=[[67, 65, 66]]), dict(parts=['y'])]
        for i, change in enumerate(changes):
            data = plan.data
            rule = data['rules'][i]
            with self.subTest(kind=rule['kind']):
                rule.update(change)
                summary = evidence_coverage(Plan.restore(data), score, harmony)
                self.assertEqual(summary['compliance'], 'failed')
                self.assertEqual([r['rule']['id'] for r in summary['rules'] if r['truth'] is False], [rule['id']])
                self.assertEqual([v['rule'] for v in summary['violations']], [rule['id']])

    def test_no_applicable_events(self):
        plan, _, harmony = formal_audit_cases()['boundary']
        score = build_score([[60, None, 64], [60, 67, 67], [67, 67, 67]])
        report = evidence_coverage(plan, score, harmony)
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertEqual(report['missing'], [dict(rule=r['id'], reason='no_applicable_events',
                                                  parts=r['parts'], section='B') for r in plan.data['rules']])
        for row in report['rules']:
            self.assertEqual((row['instances'], row['count'], row['truth'], row['cost']), ([], 0, None, None))

    def test_exact_cost_per_rule_and_total(self):
        args = formal_audit_cases()['weighted']
        summary = evidence_coverage(*args)
        self.assertEqual(summary['compliance'], 'passed')
        self.assertEqual(summary['missing'], [])
        for row, hits in zip(summary['rules'], [3, 2, 3, 3, 2], strict=True):
            self.assertIs(row['truth'], False)
            self.assertEqual((row['violations'], row['cost']), (hits, [hits * 2, 7]))
        self.assertEqual(verify_plan(*args)['exact_cost'], [26, 7])

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires Lean')
    def test_kernel_recomputes_rows_and_weighted_costs(self):
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        cases = formal_audit_cases()
        with tempfile.TemporaryDirectory() as tmp:
            for name, args in cases.items():
                audit = audit_generator(*args, Path(tmp) / f'{name}.lean', root)
                report = evidence_coverage(*args, audit=audit)
                self.assertEqual(report['compliance'], 'failed' if name == 'one_note' else 'passed')
                for row in report['rules']:
                    self.assertEqual(row['audit'], 'external_report_checked')
                    self.assertEqual(row['axioms'], audit['axioms']['ComposerProof.' + row['declaration']])
                if name == 'boundary':
                    with self.assertRaisesRegex(ValueError, 'audit does not match'):
                        evidence_coverage(*cases['one_note'], audit=audit)
                if name == 'weighted':
                    data = args[0].data
                    data['rules'][0]['weight'] = [1, 7]
                    with self.assertRaisesRegex(ValueError, 'audit does not match'):
                        evidence_coverage(Plan.restore(data), *args[1:], audit=audit)


    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires Lean')
    def test_kernel_rejects_substituted_score_and_falsified_cost(self):
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        cases = formal_audit_cases()
        substitutions = [('boundary', c.lean_score_literal(cases['boundary'][1]),
                          c.lean_score_literal(cases['one_note'][1])),
                         ('weighted', 'rule_0_hits * 2 * 7 = 6 * 7', 'rule_0_hits * 2 * 7 = 4 * 7')]
        for name, original, forged in substitutions:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as tmp:
                cert = generator_certificate(*cases[name])
                self.assertEqual(cert['source'].count(original), 1)
                target = Path(tmp) / 'Forged.lean'
                with self.assertRaisesRegex(ValueError, 'Lean failed'):
                    acceptance.audit(cert['source'].replace(original, forged), target, root, cert['expected'])
                self.assertIn('`decide` failed', target.with_suffix('.log').read_text(encoding='utf-8'))


class FormalRules(unittest.TestCase):
    def test_joint_domain_and_voice_order(self):
        p = Plan(key='C major', meter=(1, 4), sections=[('A', 1)],
                 parts={'top': (65, 69), 'mid': (60, 65), 'low': (48, 52)})
        for name, keys in [('top', [67, 69]), ('mid', [60, 64, 65]), ('low', [48, 50, 52])]:
            p = p.line(name, [Note(keys)])
        p = p.require(music_rule('triads', 'sonority', 'low', 'mid', 'top',
                                 allowed=[(0, 4, 7), (2, 5, 9)], modulo_octave=True))
        p = p.prefer(music_rule('target', 'sonority', 'top', 'mid', 'low',
                                allowed=[(69, 65, 50)]), [1, 5])
        full = solve(p, max_solutions=None, propagate=False)
        pruned = solve(p, max_solutions=None)
        self.assertEqual((len(full.record['complete']), len(pruned.record['complete'])), (18, 2))
        for r in (full, pruned):
            costs = {tuple(c._midi_pitch(line[0]['pitch']) for line in x.score['voices']): x.cost
                     for x in r.candidates}
            self.assertEqual(costs, {(67, 64, 48): Fraction(1, 5), (69, 65, 50): 0})
        self.assertTrue(any(d['rule'] == 'triads' and 52 in d['removed'] for d in pruned.record['deletions']))
        with self.assertRaisesRegex(ValueError, 'one pitch per part'):
            p.require(music_rule('bad', 'sonority', 'low', 'mid', allowed=[(48,)]))

    def test_search_matches_enumeration_and_replay(self):
        plan = mixed_plan()
        full = solve(plan, max_solutions=None, propagate=False)
        pruned = solve(plan, max_solutions=None, order='segmented')
        self.assertEqual((len(full.record['complete']), len(pruned.record['complete'])), (3, 1))
        self.assertEqual([x.score for x in full.candidates], [x.score for x in pruned.candidates])
        candidate, = pruned.candidates
        self.assertEqual(candidate.cost, Fraction(1, 3))
        self.assertEqual([x['hits'] for x in candidate.evidence['formal_rules']], [1, 0, 0, 0])
        deletion = next(x for x in pruned.record['deletions'] if x['rule'] == 'jumps')
        self.assertEqual(deletion['start'], [1, 1])
        self.assertEqual(len(deletion['events']), 3)
        project = pruned.select(candidate).commit()
        v = current(project)
        report = verify(v['score'], v['spec'])
        self.assertEqual(report['status'], 'passed')
        self.assertEqual(c._cost(report['preference_costs']), candidate.cost)
        proof = generator_certificate(plan, candidate.score, candidate.harmony)
        self.assertIn('pair_1_0_checked', proof['expected'])
        self.assertIn('rule_3_checked', proof['expected'])
        with self.assertRaisesRegex(ValueError, 'coverage'):
            check_coverage(plan, proof['source'].replace('theorem rule_1_checked', 'example'))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'piece.zip'
            release.package(project, path)
            self.assertEqual(release.replay(path, None)['status'], 'package-integrity-passed')

    def test_archived_dyad_requires_exact_v1_reconstruction(self):
        for version, sonority in ((1, False), (2, False), (1, True)):
            data = mixed_plan().data
            data['version'] = version
            plan = Plan.restore(data)
            if sonority:
                plan = plan.require(music_rule('pair', 'sonority', 'hi', 'lo', allowed=[(60, 48), (67, 48), (65, 48)]))
            result = solve(plan)
            candidate = result.candidates[0]
            project = result.select(candidate).commit()
            files = release.freeze(project)
            self.assertIn(b'def ruleTogether', files['generator.lean'])
            proof = generator_proof._certificate(plan, candidate.score, candidate.harmony,
                                                 candidate.evidence, None, dyad_v1=True)
            legacy = proof.pop('source')
            self.assertNotIn('def ruleTogether', legacy)
            for source in (legacy, legacy.replace('x.pitch.chromatic - y.pitch.chromatic', '0')):
                with self.subTest(version=version, sonority=sonority, changed=source != legacy), tempfile.TemporaryDirectory() as tmp:
                    files['generator.lean'] = source.encode()
                    files['generator.json'] = c.canonical(dict(proof, source_sha256=c.digest(source)))
                    del files['manifest.json']
                    files['manifest.json'] = c.canonical(c.package_manifest(project, files))
                    path = Path(tmp) / 'piece.zip'
                    with zipfile.ZipFile(path, 'w') as archive:
                        for name, content in files.items():
                            archive.writestr(name, content)
                    if version == 1 and not sonority and source == legacy:
                        self.assertEqual(release.replay(path, None)['status'], 'package-integrity-passed')
                        self.assertEqual(acceptance.package_sources(project, files)['generator_proof'][0], source)
                    else:
                        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                            release.replay(path, None)
                        with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                            acceptance.package_sources(project, files)

    def test_preference_order_and_exact_sum(self):
        p = Plan(key='C major', meter=(1, 4), sections=[('A', 1)], parts={'x': (60, 64)})
        p = p.line('x', [Note([60, 62, 64])])
        p = p.prefer(music_rule('tonic', 'pitch', 'x', allowed=[60]), [1, 3])
        p = p.prefer(music_rule('third', 'pitch', 'x', allowed=[64]), [2, 3])
        r = solve(p, max_solutions=None)
        self.assertEqual([x.cost for x in r.candidates], [Fraction(1, 3), Fraction(2, 3), 1])
        self.assertEqual(solve(p, max_solutions=1).candidates[0].score, r.best_explored[0].score)
        self.assertEqual(len(r.candidates), 3)

    def test_sustains_rests_and_section_edges(self):
        p = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)],
                 parts={'hi': (60, 67), 'lo': (48, 66), 'other': (50, 52)})
        p = p.line('hi', [Note(60, 2)]).line('lo', [Note(64, (3, 2)), Rest((1, 2))])
        p = p.line('other', [Note(50), Rest((1, 4)), Note(52, (3, 4))])
        crossing = music_rule('order', 'vertical', 'hi', 'lo', allowed=range(128), section='B')
        p = p.require(music_rule('constant', 'melodic', 'other', allowed=[0]))
        self.assertFalse(solve(p.require(crossing)).feasible)
        r = solve(p.prefer(crossing, [3, 7]))
        x, = r.candidates
        self.assertEqual(x.cost, Fraction(3, 7))
        melody, vertical = x.evidence['formal_rules']
        self.assertEqual(melody['checks'], [])
        self.assertEqual([row['start'] for row in vertical['checks']], [[1, 1]])

    def test_cross_section_revision_and_invalidated_proof(self):
        p = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 67)})
        p = p.line('x', [Note(60), Note([67, 62])])
        r = solve(p, max_solutions=None)
        s = r.select(next(x for x in r.candidates if c._midi_pitch(x.score['voices'][0][1]['pitch']) == 67))
        project = s.commit()
        edit = s.reopen(part='x', beats=(1, 2), fields=['pitch'])
        edit = edit.require(music_rule('step', 'melodic', 'x', allowed=[1, 2]), section='B')
        revised = solve(edit, max_solutions=None)
        x, = revised.candidates
        self.assertEqual(c._midi_pitch(x.score['voices'][0][1]['pitch']), 62)
        self.assertEqual(x.score['voices'][0][0], s.candidate.score['voices'][0][0])
        self.assertEqual(recheck(edit, x.score, x.harmony)['dependencies']['rechecked_rules'], ['step'])
        revised.select(x).commit(project)
        wrong = verify_plan(edit, s.candidate.score, x.harmony)
        self.assertEqual(wrong['violations'][0]['rule'], 'step')
        self.assertEqual(verify(s.candidate.score, current(project)['spec'])['status'], 'failed')
        altered = deepcopy(project)
        altered['versions'][-1]['spec']['generator']['plan']['rules'][0]['allowed'] = [7]
        with self.assertRaises(ValueError):
            release.freeze(altered)

    def test_invalid_configuration_rejected_on_restore(self):
        data = mixed_plan().data
        rule = data['rules'][0]
        for bad in [dict(rule, version=2), dict(rule, section='Z'), dict(rule, parts=['lo', 'hi']),
                    dict(rule, weight=[-1, 2]), dict(rule, kind='custom'), dict(rule, allowed=[]),
                    dict(rule, modulo_octave=True), dict(rule, unknown=True)]:
            with self.subTest(rule=bad), self.assertRaises(ValueError):
                Plan.restore(dict(data, rules=[bad]))
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            Plan.restore(dict(data, rules=[rule, rule]))
