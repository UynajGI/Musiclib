from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Rest, build_score, chord_tone_on_downbeat, current, exchange,
                               final_degree, in_scale, melodic_motion, music_rule, solve)
from Services.Composer.composer import decode_score, import_score
from Services.Composer import exchange_evidence


FORMATS = ('musicxml', 'lilypond', 'midi')


def plan():
    return Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (48, 78)})


def readback(target, score, fmt):
    spec = dict(rules=[dict(id='meter', value=[4, 4])], generator=dict(plan=target.data, harmony=['I']))
    raw, _ = exchange(dict(score=score, spec=spec), fmt)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / ('score.' + fmt)
        path.write_bytes(raw)
        return import_score(path, fmt)


def by_kind(report):
    return {r['rule']['kind']: r for r in report['rules']}


class ExchangeEvidence(unittest.TestCase):
    def test_three_formats_controls_cost_and_tampering(self):
        target = (plan().require(in_scale('x')).require(final_degree('x', 3))
                  .require(chord_tone_on_downbeat('x')).prefer(melodic_motion('x'), (2, 3)))
        score = build_score([[60, None, 64, None]])
        for fmt in FORMATS:
            with self.subTest(fmt=fmt):
                imported = readback(target, score, fmt)
                saved = deepcopy(imported)
                good = exchange_evidence(target, score, ['I'], imported, fmt)
                self.assertEqual(imported, saved)
                self.assertEqual(good['compliance'], 'passed', good)
                self.assertEqual(good['audit'], 'not_run')
                self.assertEqual(by_kind(good)['motion']['cost'], [8, 3])
                self.assertEqual(json.loads(json.dumps(good)), good)
                imported['voices'][0][0]['pitch']['alter'] = 1
                bad = exchange_evidence(target, score, ['I'], imported, fmt)
                self.assertEqual(bad['compliance'], 'failed')
                self.assertEqual(bad['projection']['changes'][0]['field'], 'concert_pitch')
                self.assertEqual(by_kind(bad)['scale']['status'], 'failed')
                self.assertEqual(by_kind(bad)['downbeat']['status'], 'failed')
                self.assertTrue(by_kind(bad)['final']['truth'])
                self.assertEqual(by_kind(bad)['motion']['cost'], [2, 1])
                self.assertNotEqual(bad['imported_sha256'], good['imported_sha256'])

    def test_bound_identity_missing_and_contradicted_pitch(self):
        score = build_score([[61, None, 64, 67]])
        score['voices'][0][0]['pitch'] = dict(letter='D', alter=-1, octave=4)
        target = plan().bind('x', score=score)
        for fmt in FORMATS:
            with self.subTest(fmt=fmt):
                imported = readback(target, score, fmt)
                report = exchange_evidence(target, score, ['I'], imported, fmt)
                item = by_kind(report)['material']
                self.assertEqual(report['compliance'], 'incomplete', report)
                self.assertIsNone(item['truth'])
                self.assertIn('event_identity', item['missing'])
                self.assertEqual('enharmonic_spelling' in item['missing'], fmt == 'midi')
                self.assertEqual(report['violations'], [])
                imported['voices'][0][0]['pitch'] = dict(letter='D', alter=0, octave=4)
                changed = exchange_evidence(target, score, ['I'], imported, fmt)
                violation = by_kind(changed)['material']
                self.assertIs(violation['truth'], False)
                self.assertEqual((violation['status'], violation['violations']), ('failed', 1))
                self.assertIn('event_identity', violation['missing'])
                self.assertEqual(violation['instances'][0]['events'][0], changed['events'][0]['id'])
                self.assertEqual(changed['events'][0]['key'], 62)
                self.assertEqual(changed['compliance'], 'failed')
        xml = readback(target, score, 'musicxml')
        xml['voices'][0][0]['pitch'] = dict(letter='C', alter=1, octave=4)
        respelled = exchange_evidence(target, score, ['I'], xml, 'musicxml')
        self.assertEqual(respelled['projection']['status'], 'passed')
        self.assertEqual(by_kind(respelled)['material']['status'], 'failed')

    def test_missing_id_on_decoded_score_and_split_rest(self):
        target = Plan(key='C major', meter=(4, 4), sections=[('A', 3)], parts={'x': (60, 70)})
        target = target.line('x', [Rest(5), Note(61, 5), Note(68, 2)])
        result = solve(target, max_solutions=1)
        version = current(result.select(result.candidates[0]).commit())
        raw, _ = exchange(version, 'musicxml')
        imported = decode_score(raw, 'musicxml')
        report = exchange_evidence(target, version['score'], ['I'] * 3, imported, 'musicxml')
        self.assertEqual(report['projection']['rest_segmentation'], [0])
        self.assertEqual(by_kind(report)['material']['missing'], ['rest_segmentation'])
        self.assertEqual(report['compliance'], 'incomplete')

    def test_duration_end_time_and_missing_voice(self):
        score = build_score([[60, None, 64, 67]])
        for fmt in FORMATS:
            imported = readback(plan(), score, fmt)
            imported['voices'][0][-1]['duration'] = [1, 2]
            report = exchange_evidence(plan(), score, ['I'], imported, fmt)
            self.assertEqual(by_kind(report)['form_length']['status'], 'failed')
            self.assertEqual({x['field'] for x in report['projection']['changes']}, {'duration', 'end_time'})
            imported['voices'].append(deepcopy(imported['voices'][0]))
            report = exchange_evidence(plan(), score, ['I'], imported, fmt)
            self.assertEqual(report['missing'], [dict(reason='voice_assignment')])
            self.assertEqual(report['compliance'], 'failed')

    def test_lyric_attacks_are_observable_without_text(self):
        target = plan().lyrics('x', [(0, '春'), (1, '风')])
        candidate, = solve(target.line('x', [Note(60), Note(62), Rest(2)]), max_solutions=1).candidates
        for fmt in FORMATS:
            imported = readback(target, candidate.score, fmt)
            result = exchange_evidence(target, candidate.score, ['I'], imported, fmt)
            self.assertEqual(result['compliance'], 'incomplete')
            self.assertTrue(by_kind(result)['lyric_onsets']['truth'])
            self.assertEqual(by_kind(result)['lyric_text']['missing'], ['source.syllable'])
            imported['voices'][0][1]['pitch'] = None
            changed = exchange_evidence(target, candidate.score, ['I'], imported, fmt)
            self.assertFalse(by_kind(changed)['lyric_onsets']['truth'])
            self.assertEqual(changed['compliance'], 'failed')

    def test_midi_spelling_independent_of_soft_cost(self):
        target = plan().require(music_rule('resolve', 'leap-recovery', 'x'))
        target = target.prefer(music_rule('tonic', 'pitch', 'x', allowed=[60]), (2, 7))
        score = build_score([[60, 65, 64, None]])
        for fmt in FORMATS:
            imported = readback(target, score, fmt)
            report = exchange_evidence(target, score, ['I'], imported, fmt)
            rows = by_kind(report)
            self.assertEqual(rows['pitch']['cost'], [4, 7])
            self.assertEqual(rows['pitch']['violations'], 2)
            self.assertIs(rows['pitch']['truth'], False)
            self.assertEqual(report['violations'], [])
            self.assertEqual(rows['leap-recovery']['missing'], ['enharmonic_spelling'] if fmt == 'midi' else [])
            self.assertEqual(report['compliance'], 'incomplete' if fmt == 'midi' else 'passed')

    def test_missing_clock_and_merged_rests_do_not_mask_visible_violations(self):
        target = Plan(key='C major', meter=(4, 4), sections=[('A', 1), ('B', 1)],
                      parts={'x': (48, 78), 'y': (48, 78)}).tempo(120)
        target = target.media(fps=25, cues=[('x', 0, 0, 0)], edges=[('A', 'B')])
        score = build_score([[60, 60, 60, None, None, 62, 62, 62], [64] * 8])
        imported = readback(target, score, 'midi')
        report = exchange_evidence(target, score, ['I', 'I'], imported, 'midi')
        self.assertEqual(by_kind(report)['transition']['missing'], ['rest_segmentation'])
        self.assertEqual(report['compliance'], 'incomplete')
        score['voices'][1][4]['pitch']['alter'] = 1
        score['voices'][0][0]['pitch'] = None
        imported = readback(target, score, 'midi')
        invalid = exchange_evidence(target, score, ['I', 'I'], imported, 'midi')
        self.assertEqual(invalid['projection']['status'], 'passed')
        self.assertEqual(invalid['compliance'], 'failed')
        rows = by_kind(invalid)
        self.assertEqual(rows['frame']['status'], 'failed')
        self.assertIn('performance_clock', rows['frame']['missing'])
        self.assertEqual(rows['transition']['status'], 'failed')

    def test_midi_chord_violation_despite_missing_spelling(self):
        target = Plan(key='C major', meter=(2, 4), sections=[('A', 1)], parts={p: (40, 79) for p in 'satb'})
        target = target.progression([(1, 'V'), (1, 'I')], chorale=True, cadence='perfectAuthentic')
        score = build_score([[71, 72], [67, 63], [62, 60], [55, 48]])
        imported = readback(target, score, 'midi')
        result = exchange_evidence(target, score, ['V', 'I'], imported, 'midi')
        row = by_kind(result)['strict_satb']
        self.assertEqual(row['missing'], ['enharmonic_spelling'])
        self.assertEqual(row['status'], 'failed')
        self.assertTrue(any(c['kind'] == 'chord_tone' and not c['valid'] for c in row['instances'][0]['checks']))
        self.assertEqual(result['compliance'], 'failed')

    def test_no_formal_rules_preserves_missing_status(self):
        score = build_score([[60, 62, 64, 67]])
        report = exchange_evidence(plan(), score, ['I'], readback(plan(), score, 'musicxml'), 'musicxml')
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertEqual(report['missing'], [dict(reason='no_formal_rules')])

    def test_native_all_rest_has_no_applicable_instances(self):
        target = plan().mode('x', degrees={'Sa': 0, 'Re': 2}, ascending=['Sa', 'Re'],
                             descending=['Re', 'Sa'], cycle=2, landing='Sa')
        score = build_score([[None] * 4])
        for fmt in FORMATS:
            with self.subTest(fmt=fmt):
                imported = readback(target, score, fmt)
                report = exchange_evidence(target, score, ['I'], imported, fmt)
                row = by_kind(report)['native_path_and_cycle']
                self.assertEqual((row['status'], row['count']), ('incomplete', 0))
                self.assertIsNone(row['truth'])
                self.assertIsNone(row['violations'])
                self.assertIsNone(row['cost'])
                self.assertIn('no_applicable_events', row['missing'])
                self.assertEqual(report['violations'], [])
                self.assertEqual(report['compliance'], 'incomplete')

    def test_no_applicable_notes_and_unknown_format(self):
        target = plan().require(in_scale('x'))
        score = build_score([[None] * 4])
        imported = readback(target, score, 'midi')
        report = exchange_evidence(target, score, ['I'], imported, 'midi')
        self.assertEqual(report['compliance'], 'incomplete')
        self.assertEqual(by_kind(report)['scale']['missing'], ['no_applicable_events'])
        with self.assertRaisesRegex(ValueError, 'format'):
            exchange_evidence(target, score, ['I'], imported, 'unknown')
