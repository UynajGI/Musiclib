from copy import deepcopy
import os
from pathlib import Path
import tempfile
import unittest

from Services.Composer import (Grammar, Note, Plan, Relative, Rest, acceptance, audit_generator, bass_on_root,
                               build_score, check_coverage, composer as c, current,
                               evidence_coverage, generator_certificate, learn_style, solve)
from Services.Composer.generator_proof import replay_generator


def audit_cases():
    cases = {}

    def pair(name, plan, harmony, good, bad):
        cases[name] = plan, build_score(good), harmony
        cases[name + '_bad'] = plan, build_score(bad), harmony

    cadence = Plan(key='C major', meter=(3,4), sections=[('A',1)],
                   parts={'s':(65,75), 'a':(60,70), 'b':(40,52)})
    cadence = cadence.progression([(2,'V9'), (1,'I')], cadence='perfectAuthentic')
    pair('dominant', cadence, ['V9','I'], [[69,71,72], [65,65,64], [43,43,48]],
         [[69,71,67], [65,65,None], [43,43,48]])
    minor = Plan(key='C minor', meter=(2,4), sections=[('A',1)], parts={'s':(65,75), 'b':(43,55)})
    minor = minor.progression([(1,'I@2'), (1,'V')], cadence='half')
    pair('minor', minor, ['I@2','V'], [[72,71], [55,55]], [[72,67], [55,55]])
    mod = Plan(key='C major', meter=(1,4), sections=[('A',1), ('B',1)],
               parts={'s':(60,75), 'b':(40,55)})
    mod = mod.progression([(1,'V7/V'), (1,['I','V'])], keys={'B':'G major'})
    cases['modulation'] = mod, build_score([[66,67], [50,43]]), ['V7/V','I']
    cases['modulation_bad'] = mod, build_score([[66,69], [50,50]]), ['V7/V','V']
    plan = Plan(key='C major', meter=(3,4), sections=[('A',2)],
                parts={'s':(48,80), 'a':(48,78), 'b':(36,72), 'r':(36,75)})
    g = Grammar(6, {'bar': [(1,'head R(1) L(1) X(1)')],
                    'head': [(1,'C(1) S(1) A(1)'), (1,'X(3)', {'section':'B'})]}, colours=(0,))
    plan = plan.phrase('s','A',g).contour('s','A',peak=4,ending=5)
    plan = plan.texture('s','A','melody').texture('a','A','accompaniment',pattern=[1,2,0])
    plan = plan.texture('b','A','bass').texture('r','A','silent')
    plan = plan.require(Grammar.bar(3, [(1,'C(3)'), (1,'C(1) S(2)')]), part='b')
    note = dict(pitch=48, duration=[3,1])
    pair('structure', plan, ['I','I'],
         [[60,62,71,None,72,67], [48,52,None,60,64,None], [note,note], [None]*6],
         [[60,62,70,None,71,65], [74,64,None,60,64,None],
          [dict(note,pitch=50),note], [None]*5+[60]])
    shared = Plan(key='C major', meter=(1,4), sections=[('x',1),('A',1),('y',1),('B',1)],
                  parts={'lead':(60,67)}).share('lead',source='A',target='B',fields=['theme'],transpose=2)
    held = dict(pitch=60,duration=[2,1])
    pair('sustain', shared, ['I']*4, [[held,dict(held,pitch=62)]], [[held,dict(held,pitch=64)]])
    return cases


def audit_tampering(directory, lean_root):
    cases = audit_cases()
    rejected = []
    for name in ('dominant','minor','structure','sustain'):
        plan, score, harmony = cases[name]
        bad = cases[name+'_bad'][1]
        cert = generator_certificate(plan, score, harmony)
        source = cert['source'].replace(c.lean_score_literal(score), c.lean_score_literal(bad), 1)
        target = Path(directory) / f'{name}_tampered.lean'
        try:
            acceptance.audit(source, target, Path(lean_root), cert['expected'])
        except ValueError:
            log = target.with_suffix('.log').read_text(encoding='utf-8')
            if 'decide' not in log or 'false' not in log:
                raise
            rejected.append(name)
        else:
            raise AssertionError('kernel accepted altered score: ' + name)
    return rejected


class GeneratorTimeline(unittest.TestCase):
    def assert_failed_rules(self, args, expected):
        coverage = evidence_coverage(*args)
        self.assertEqual(coverage['missing'], [])
        self.assertEqual(coverage['compliance'], 'failed' if expected else 'passed')
        self.assertEqual({row['declaration'] for row in coverage['rules'] if row['truth'] is False},
                         {name + '_checked' for name in expected})
        for row in coverage['rules']:
            self.assertIn(row['declaration'], coverage['declarations'])
            self.assertIsNotNone(row['truth'])

    def test_density_and_layers_do_not_change_contour_or_texture_truth(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={'x': (60, 67)})
        plan = plan.texture('x', 'A', 'melody').contour('x', 'A', peak=1)
        score = build_score([[60, 62]])
        for candidate, expected in [
            (plan.density('x', 'A', minimum=2, maximum=2), set()),
            (plan.density('x', 'A', minimum=1, maximum=1), {'density_0'}),
            (plan.layers('A', minimum=0, maximum=0), {'layers_0'}),
        ]:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as tmp:
                args = candidate, score, ['I']
                self.assert_failed_rules(args, expected)
                if root := os.environ.get('COMPOSER_LEAN_ROOT'):
                    audit = audit_generator(*args, Path(tmp) / 'Independent.lean', Path(root))
                    self.assertEqual(audit['program'], 'failed' if expected else 'passed')

    def test_single_parameter_changes(self):
        cases = audit_cases()
        for group, index, changes, expected in [
            ('grammars', 0, dict(productions={'bar': [[1, 'R(3)']]}), {'grammar_0', 'grammar_1'}),
            ('phrases', 0, dict(colours=[1]), {'phrase_0'}),
            ('contours', 0, dict(ending=4), {'contour_0'}),
            ('textures', 3, dict(role='accompaniment'), {'texture_3'}),
            ('textures', 1, dict(pattern=[1, 3, 0]), {'pattern_1'}),
            ('shares', 0, dict(transpose=1), {'return_0'}),
        ]:
            with self.subTest(group=group, index=index):
                plan, score, harmony = cases['sustain' if group == 'shares' else 'structure']
                data = plan.data
                item = data[group][index]
                item.get('grammar', item).update(changes)
                self.assert_failed_rules((Plan.restore(data), score, harmony), expected)

    def test_single_score_changes(self):
        plan, score, harmony = audit_cases()['structure']
        self.assert_failed_rules((plan, score, harmony), set())
        for part, index, pitch, expected in [(0, 2, 69, 'phrase_0'), (0, 5, 65, 'contour_0'),
                                              (3, 0, 60, 'texture_3'), (1, 1, 53, 'pattern_1')]:
            with self.subTest(rule=expected):
                changed = deepcopy(score)
                changed['voices'][part][index]['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
                self.assert_failed_rules((plan, changed, harmony), {expected})
        changed = deepcopy(score)
        bass = changed['voices'][2]
        bass[0]['duration'] = [2, 1]
        bass.insert(1, dict(bass[0], duration=[1, 1], id='split'))
        self.assert_failed_rules((plan, changed, harmony), {'grammar_0'})

    def test_structure_rule_coverage(self):
        cases = audit_cases()
        for label in ('structure','structure_bad'):
            coverage = evidence_coverage(*cases[label])
            kinds = {'grammar','phrase','contour','texture','pattern'}
            rows = [r for r in coverage['rules'] if r['rule']['kind'] in kinds]
            self.assertEqual({r['rule']['kind'] for r in rows},kinds)
            self.assertEqual(coverage['missing'],[])
            self.assertEqual(coverage['compliance'],'failed' if label.endswith('_bad') else 'passed')
            self.assertTrue(all(r['declaration'] in coverage['declarations'] for r in rows))
            if label=='structure':
                self.assertTrue(all(r['truth'] is True for r in rows))
            else:
                self.assertTrue(any(r['truth'] is False for r in rows))
            self.assertTrue(all(r['instances'][0]['events'] for r in rows))
            self.assertTrue(all(r['audit']=='pending' for r in rows))

    def test_examples(self):
        expected = {'dominant':['cadence','resolution_1_0','resolution_1_1'],
                    'minor':['resolution_1_0'], 'modulation':['function_1'],
                    'structure':['phrase_0','grammar_0','contour_0','texture_0','texture_2',
                                 'texture_3','pattern_1'], 'sustain':['return_0']}
        for name, args in audit_cases().items():
            with self.subTest(name=name):
                bad = name.endswith('_bad')
                cert = generator_certificate(*args)
                self.assertEqual(cert['program'], 'failed' if bad else 'passed')
                for theorem in expected[name.removesuffix('_bad')]:
                    marker = f'theorem {theorem}_checked :'
                    body = cert['source'].split(marker)[1].split(':= by decide')[0]
                    self.assertTrue(body.strip().endswith('= false' if bad else '= true'))
                    with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
                        check_coverage(args[0], cert['source'].replace(marker, ''))

    def test_grammar_duration_and_alternatives(self):
        p = Plan(key='C major', meter=(2,4), sections=[('A',1)], parts={'x':(60,64)})
        p = p.require(Grammar.bar(2, [(1,'C(1) C(1)'), (1,'S(1) S(1)')]))
        good = generator_certificate(p, build_score([[62,64]]), ['I'])
        self.assertEqual(good['program'], 'passed')
        self.assertIn('(.chord,', good['source'])
        self.assertIn('(.scale,', good['source'])
        changed = build_score([[dict(pitch=62,duration=[1,2]),dict(pitch=64,duration=[3,2])]])
        bad = generator_certificate(p, changed, ['I'])
        self.assertEqual(bad['program'], 'failed')
        self.assertIn('= false := by decide',bad['source'].split('theorem grammar_0_checked')[1])

    def test_rests_and_previous(self):
        plan = Plan(key='C major', meter=(2,4), sections=[('A',1)], parts={'bass':(48,50)})
        for propagation in (False, True):
            for first in ([Note(48), Rest()], [Note(48), Note(Relative('previous',1))]):
                result = solve(plan.require(bass_on_root()).rhythm('bass', [first,[Note(50,2)]]),
                               propagate=propagation, max_solutions=None)
                self.assertEqual(len(result.candidates), int(isinstance(first[1], Rest)))
            rhythms = [[Note(Relative('previous',1),2)], [Note(48,2)], [Rest(),Note(48)]]
            result = solve(plan.require(bass_on_root()).rhythm('bass', rhythms),
                           propagate=propagation, max_solutions=None)
            self.assertEqual(len(result.candidates), 1)
            self.assertEqual(result.candidates[0].assignment['r:bass:0'], 1)

    def test_selected_derivation(self):
        p = Plan(key='C major', meter=(1,4), sections=[('A',1)], parts={'x':(62,62)})
        p = p.require(Grammar.bar(1, [(1,'C(1)'),(1,'S(1)')]))
        for propagate in (False, True):
            result = solve(p, max_solutions=None, propagate=propagate)
            self.assertEqual(len(result.candidates), 1)
            row = result.candidates[0]
            key = 'r:x:0'
            options = result.record['rhythm'][key]
            self.assertEqual(options[row.assignment[key]]['derivations'][0]['row']['events'][0][0], 'S')
            wrong = next(i for i,o in enumerate(options) if o['derivations'][0]['row']['events'][0][0]=='C')
            version = deepcopy(current(result.select(row).commit()))
            row.assignment[key] = wrong
            with self.assertRaisesRegex(ValueError, 'hard constraint'):
                result.select(row).commit()
            frozen = version['spec']['generator']
            frozen['assignment'][key] = wrong
            for choice in frozen['record']['complete']:
                if not choice['violations']:
                    choice['assignment'][key] = wrong
            frozen['identity'] = c.digest([version['version_id'], {k:v for k,v in frozen.items() if k!='identity'}])
            with self.assertRaisesRegex(ValueError, 'hard constraint'):
                replay_generator(version, None)

    def test_overlapping_sources(self):
        plan = Plan(key='C major', meter=(1,4), sections=[('A',1)], parts={'x':(60,64)})
        g = Grammar.bar(1, [(1,'X(1)')])
        actions = [lambda p:p.phrase('x','A',g),lambda p:p.require(g),
                   lambda p:p.texture('x','A','accompaniment',pattern=[1])]
        for i, first in enumerate(actions):
            for j, second in enumerate(actions):
                if i != j:
                    with self.assertRaises(ValueError):
                        second(first(plan))

    def test_length_ranking(self):
        plan = Plan(key='C major', meter=(2,4), sections=[('A',1)], parts={'x':(60,60)})
        models = [learn_style(build_score([[60]*n]),license='CC0',version='1') for n in (1,2)]
        for p in (plan.rhythm('x', [[2], [1,1]]), plan.phrase('x','A', Grammar.bar(2,[(1,'X(2)'),(1,'X(1) X(1)')]))):
            def lengths(candidate):
                result = solve(candidate, max_solutions=None)
                self.assertEqual(result.record['stop'], 'exhausted')
                return [len(x.score['voices'][0]) for x in result.candidates]
            self.assertEqual(lengths(p.style(models[0])), [1,2])
            self.assertEqual(lengths(p.style(models[1])), [2,1])
            self.assertEqual(lengths(p.style(models[1],enabled=False)), lengths(p))

    def test_shared_windows(self):
        p, _, _ = audit_cases()['sustain']
        for propagate in (False, True):
            r = solve(p.line('lead',[Note(60,2),Note([62,64],2)]),propagate=propagate,max_solutions=None)
            self.assertEqual(len(r.candidates),1)
            self.assertEqual(c._midi_pitch(r.candidates[0].score['voices'][0][1]['pitch']),62)
        plan = Plan(key='C major',meter=(2,4),sections=[('A',1),('B',1)],parts={'x':(60,64)})
        plan = plan.share('x',source='A',target='B',fields=['pitch'])
        self.assertFalse(solve(plan.line('x',[Note(60,2),Note(60),Note(60)])).feasible)

    def test_legacy(self):
        p, score, harmony = audit_cases()['sustain']
        legacy = Plan.restore(dict(p.data,version=1))
        cert = generator_certificate(legacy, score, harmony)
        self.assertIn('transformed_events', cert['scope']['projected'])
        self.assertNotIn('returnEvents', cert['source'])
        p, score, harmony = audit_cases()['dominant']
        legacy = Plan.restore(dict(p.data,version=1))
        self.assertIn('functional_progression', generator_certificate(legacy,score,harmony)['scope']['python_only'])
