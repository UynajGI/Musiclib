from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import tempfile
import unittest
import zipfile

from Services.Composer import (
    Note, Plan, Rest, check_coverage, current, generator_certificate, music_rule,
    parallel_perfect_rule, recheck, release, solve, verify, verify_plan,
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
