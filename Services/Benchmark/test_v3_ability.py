import unittest
from copy import deepcopy

from Services.Benchmark.benchmark import _contains_answer_key, digest
from Services.Benchmark.v3.ability import ABILITIES, assess_ability
from Services.Benchmark.v3.acceptance import coverage_provenance
from Services.Benchmark.v3.bank import imported_task
from Services.Benchmark.v3.task_protocol import compile_task
from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan, scale


def source(ability, plan, score, harmony):
    kind = 'constrained_generation'
    return dict(id='exercise', work='exercise', split='dev', collection='exercises', license='project-generated',
                uri='urn:musiclib:exercise', permission='test', evaluation=True, training=False,
                kind=kind, score=score, sha256=digest(score), level='L2', difficulty='standard',
                axes=dict(ability=ability, tradition='western_tonal', task=kind),
                specification=dict(plan=plan.data, rules=['range'], harmony=harmony, tradition='western_tonal'))


def plan(parts, bars, width):
    return Plan(key='C major', meter=(width, 4), parts={p: (48, 84) for p in parts}, sections=bars)


class AbilityTest(unittest.TestCase):
    def check_evidence(self, record):
        task = imported_task(record)
        result = assess_ability(record, task, record['score'])
        self.assertTrue(result['passed'], result)
        self.assertGreater(result['evidence']['checks'], 0)
        changed = deepcopy(task)
        changed['input']['plan']['bpm'] += 1
        self.assertEqual(assess_ability(record, changed, record['score'])['status'], 'failed')
        self.assertFalse(assess_ability(dict(record, sha256='0'*64), task, record['score'])['passed'])

    def test_label_is_not_evidence(self):
        self.assertEqual(len(ABILITIES), 8)
        for ability in ABILITIES:
            with self.subTest(ability=ability):
                r = source(ability, plan('x', [('A', 1)], 1), build_score([[60]]), ['I'])
                result = assess_ability(r, imported_task(r), r['score'])
                self.assertEqual(result['status'], 'missing', result)

    def test_rhythm(self):
        r = source('rhythm_meter', plan('x', [('A', 1)], 2).rhythm('x', [[1, 1]]),
                   build_score([[60, 60]]), ['I'])
        self.check_evidence(r)
        task = compile_task(r)
        self.assertTrue(assess_ability(r, task, r['score'])['passed'])
        r['axes'].update(voices='solo', extent='bars', level='L2')
        r['scale'] = 'rhythm_meter'
        self.assertEqual(coverage_provenance(r, imported_task(r)), ([], []))
        r['axes']['ability'] = 'form'
        self.assertIn('ability evidence', coverage_provenance(r, imported_task(r))[1])

    def test_mode(self):
        degrees = dict(zip('abcdefg', scale('C major'), strict=True))
        p = plan('x', [('A', 1)], 3).mode('x', degrees=degrees, ascending=list(degrees),
                                          descending=list(reversed(degrees)), cycle=2, landing='a')
        score = build_score([[60, 64, 60]])
        for event, degree in zip(score['voices'][0], 'aca', strict=True):
            event['source'] = dict(degree=degree)
        self.check_evidence(source('mode', p, score, ['I']))

    def test_texture(self):
        p = plan('xy', [('A', 1)], 1).texture('x', 'A', 'melody')
        self.check_evidence(source('texture', p, build_score([[67], [60]]), ['I']))

    def test_motif(self):
        p = plan('x', [('A', 1)], 4).develop('x', (0, 2), at=2)
        self.check_evidence(source('motif_theme', p, build_score([[60, 62]*2]), ['I']))
        data = p.data
        self.assertFalse(_contains_answer_key({'plan': data}))
        data['motives'][0]['target'] = 'undeclared'
        self.assertTrue(_contains_answer_key({'plan': data}))
        data['motives'][0]['target'] = {'voices': []}
        self.assertTrue(_contains_answer_key({'plan': data}))

    def test_form(self):
        p = plan('x', [('A', 1), ('B', 1), ('C', 1)], 2).share('x', source='A', target='C', fields=['theme'])
        interval = [60, 62]
        self.check_evidence(source('form', p, build_score([interval+interval[::-1]+interval]), ['I']*3))

    def test_playability(self):
        p = plan('x', [('A', 1)], 1).ensemble({'x': 'flute'})
        self.check_evidence(source('playability', p, build_score([[72]]), ['I']))

    def test_orchestration(self):
        p = plan('xy', [('A', 1)], 1).ensemble({'x': 'flute', 'y': 'violin'})
        p = p.share('x', source='A', target='A', target_part='y', fields=['theme'])
        r = source('orchestration', p, build_score([[72], [72]]), ['I'])
        r['kind'] = r['axes']['task'] = 'local_edit'
        r['specification'].update(input_score=r['score'], locks=['input-v0-e0'], window=dict(start=0, end=1))
        self.check_evidence(r)

    def test_modulation(self):
        p = plan('wxyz', [('A', 1), ('B', 2)], 1)
        p = p.progression([(1, 'I'), (1, 'V'), (1, 'I')], keys={'B': 'F major'})
        chords = [(48, 60, 64, 67)]*2 + [(53, 60, 65, 69)]
        self.check_evidence(source('modulation', p, build_score([list(v) for v in zip(*chords)]), ['I', 'V', 'I']))
