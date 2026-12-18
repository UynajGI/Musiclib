from copy import deepcopy
import json
import unittest

from Services.Composer import Note, Plan, Rest, build_score, current, solve, verify_plan, windows
from Services.Composer.ensemble import keyboard_reduction
from Services.Composer.generator_proof import replay_generator


class KeyboardReduction(unittest.TestCase):
    def test_sixteen_voices(self):
        parts = {f'v{i}': (36+3*i, 36+3*i) for i in range(16)}
        source = Plan(key='C major', meter=(4,4), sections=[('A',1)], parts=parts)
        score = solve(source, max_solutions=1).candidates[0].score
        original = deepcopy(score)
        reduced, report = keyboard_reduction(source, score, preserve=['v0','v15'], hand_capacity=3,
                                             hand_span=6, player='P')
        self.assertEqual(score, original)
        self.assertEqual(report['status'], 'feasible')
        self.assertEqual(len(report['kept']), 6)
        self.assertEqual(len(report['omitted']), 10)
        self.assertEqual({r['reason'] for r in report['omitted']}, {'hand_conflict'})
        self.assertCountEqual([r['event'] for r in report['kept']+report['omitted']],
                              [e['id'] for line in score['voices'] for e in line])
        self.assertEqual({r['part']:r['pitch'] for r in report['kept'] if r['part'] in ('v0','v15')},
                         {'v0':36,'v15':81})
        self.assertEqual((reduced, report), keyboard_reduction(source, score, preserve=['v0','v15'],
                                                              hand_capacity=3, hand_span=6, player='P'))
        result = solve(Plan.restore(reduced.data), max_solutions=1)
        candidate = result.candidates[0]
        self.assertEqual(verify_plan(reduced, candidate.score, candidate.harmony)['status'], 'passed')
        self.assertEqual({r['player'] for r in candidate.evidence['players']}, {'P'})
        mapping = {r['event']:r for r in report['kept']}
        for row in candidate.evidence['players']:
            event = mapping[row['event']]
            self.assertEqual((row['part'],row['start'],row['end'],row['concert']),
                             (event['target'],event['start'],event['end'],event['pitch']))
        for frame in windows(candidate.score):
            by_hand = {hand:[n['key'] for n in frame['active'] if mapping[n['id']]['hand'] == hand]
                       for hand in ('left','right')}
            for keys in by_hand.values():
                self.assertEqual(len(keys), 3)
                self.assertLessEqual(max(keys)-min(keys), 6)
            self.assertLess(max(by_hand['left']), min(by_hand['right']))
        version = current(result.select(candidate).commit())
        self.assertTrue(replay_generator(version, None)['expected'])
        self.assertEqual(json.loads(json.dumps(report)), report)

    def test_sustains_pickup_tempo_and_late_protected_attack(self):
        source = Plan(key='D minor', meter=(4,4), pickup=(1,2), meter_changes={1:(3,4)},
                      sections=[('A',1),('B',1)], parts={p:(0,127) for p in ('top','low','long','kit')})
        source = source.line('top', [Rest((1,2)),Note(74,2,'melody'),Rest()])
        source = source.line('low', [Note(38,(5,2),'bass'),Rest()]).lock('low',['pitch'])
        source = source.line('long', [Note(65,(7,2),'sustain')])
        source = source.drum_line('kit', [Note(36,(7,2),'kick')]).tempo(104)
        source = source.perform(seed=7, tempi=[((1,2),80)], velocity={'top':97})
        score = solve(source, max_solutions=1).candidates[0].score
        reduced, report = keyboard_reduction(source, score, preserve='top', hand_capacity=1)
        self.assertEqual({r['event']:r['reason'] for r in report['omitted']},
                         {'kick':'percussion','sustain':'hand_conflict'})
        self.assertEqual(reduced.boundaries, source.boundaries)
        self.assertEqual(reduced.data['bpm'], 104)
        self.assertEqual(reduced.data['performance']['tempi'], [[[1,2],80]])
        candidate = solve(reduced, max_solutions=1).candidates[0]
        self.assertEqual({r['event']:(r['start'],r['end'],r['velocity']) for r in candidate.evidence['players']},
                         {'melody':([1,2],[5,2],97), 'bass':([0,1],[5,2],64)})
        self.assertTrue(all(line[-1]['pitch'] is None for line in candidate.score['voices']))

    def test_original_register_before_displacement(self):
        score = build_score([[dict(pitch=65,duration=[2,1])],[None,89]])
        source = Plan.from_score(score)
        reduced, report = keyboard_reduction(source, score, max_octaves=0)
        self.assertEqual([(r['pitch'],r['hand']) for r in report['kept']], [(65,'left'),(89,'right')])
        self.assertTrue(solve(reduced, max_solutions=1).feasible)

    def test_octave_and_exact_release(self):
        score = build_score([[12, 120], [None, None]])
        source = Plan.from_score(score)
        reduced, report = keyboard_reduction(source, score, max_octaves=1)
        self.assertEqual([(r['pitch'],r['octaves']) for r in report['kept']], [(24,1),(108,-1)])
        self.assertEqual([r['concert'] for r in solve(reduced, max_solutions=1).candidates[0].evidence['players']],
                         [24,108])
        missing, report = keyboard_reduction(source, score, max_octaves=0)
        self.assertIsNone(missing)
        self.assertEqual({r['reason'] for r in report['omitted']}, {'range'})
        score = build_score([[60,None],[None,60]])
        reduced, report = keyboard_reduction(Plan.from_score(score), score, preserve=['v0','v1'])
        self.assertEqual(len(reduced.data['names']), 1)
        self.assertEqual(len(solve(reduced, max_solutions=1).candidates[0].evidence['players']), 2)

    def test_non_greedy_preservation_and_conflicts(self):
        score = build_score([[60,60],[None,79],[None,83]])
        source = Plan.from_score(score).lock('v0',['pitch'])
        reduced, report = keyboard_reduction(source, score, preserve=['v1','v2'], hand_span=4)
        self.assertEqual([r['hand'] for r in report['kept'] if r['part']=='v0'], ['right','left'])
        self.assertTrue(solve(reduced, max_solutions=1).feasible)
        for limits in (dict(hand_span=3),dict(hand_capacity=1)):
            missing, report = keyboard_reduction(source, score, preserve=['v1','v2'], **limits)
            self.assertIsNone(missing)
            self.assertEqual(report['status'], 'infeasible_in_domain')
            self.assertEqual(report['conflict']['kind'], 'hand_conflict')
        wrong = deepcopy(score)
        wrong['voices'][0][0]['pitch']['octave'] += 1
        with self.assertRaisesRegex(ValueError, 'lock'):
            keyboard_reduction(source, wrong)
        score = build_score([[109],[60]])
        missing, report = keyboard_reduction(Plan.from_score(score).lock('v0',['pitch']), score)
        self.assertIsNone(missing)
        self.assertEqual(report['conflict']['kind'], 'range')

    def test_invalid_arguments_and_source(self):
        score = build_score([[60],[72]])
        plan = Plan.from_score(score)
        for options in (dict(hand_span=0),dict(hand_capacity=6),dict(hand_capacity=True),
                        dict(max_octaves=-1),dict(preserve='unknown'),dict(player='')):
            with self.subTest(options=options), self.assertRaises(ValueError):
                keyboard_reduction(plan, score, **options)
        for change in (dict(id='input-v1-e0'),dict(duration=[3,1]),dict(tie='start'),dict(velocity=128)):
            wrong = deepcopy(score)
            wrong['voices'][0][0].update(change)
            with self.assertRaises(ValueError):
                keyboard_reduction(plan, wrong)
