from copy import deepcopy
from fractions import Fraction
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Note, Plan, Relative, Rest, audit_generator, build_score,
                               chord_tone_on_downbeat, transform)
from examples.composer_rule_matrix import rule_matrix


_LINKS = {kind + '_0': kind for kind in ('return', 'motive', 'frame', 'transition')}


def _links():
    plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1), ('C', 1)],
                parts={'lead': (60, 72), 'echo': (60, 72)}).tempo(120)
    plan = plan.share('lead', source='A', target='C', fields=['theme'], transpose=2)
    plan = plan.develop('echo', (0, 2), at=4, reverse=True, transpose=2)
    plan = plan.media(fps=25, cues=[('lead', 3, 38, Fraction(1, 2))], edges=[('A', 'B')])
    score = build_score([[60, 62, 62, 64, 62, 64], [65, 67, 67, 69, 69, 67]])
    return plan, score, ['I'] * 3


def _grid(part, transpose):
    plan = Plan(key='C major', meter=(2, 4), sections=[('A', 2)],
                parts={'x': (60, 72), 'y': (60, 72), 'z': (60, 72)}).harmony(['I', 'V'])
    plan = plan.polymeter('x', meter=(1, 4), bars=4).polymeter('y', meter=(1, 4), bars=4)
    plan = plan.require(chord_tone_on_downbeat(part, grid='part'))
    return plan.line('z', transform([Rest(2), Note(Relative('chord', 1), 2)], transpose=transpose))


def _changed(score, voice, index, pitch):
    result = deepcopy(score)
    result['voices'][voice][index]['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
    return result


class LinksMatrix(unittest.TestCase):
    def check_matrix(self, plan, score, harmony, expected, failed):
        args = plan, score, harmony
        audit = None
        if root := os.environ.get('COMPOSER_LEAN_ROOT'):
            with TemporaryDirectory() as directory:
                audit = audit_generator(*args, Path(directory) / 'Links.lean', Path(root))
        report = rule_matrix(*args, audit=audit)
        self.assertEqual(report['compliance'], 'failed' if failed else 'passed', report['violations'])
        self.assertEqual(report['audit'], 'external_report_checked' if audit else 'pending')
        for field in ('missing', 'unmapped_rules', 'unlinked_declarations'):
            self.assertEqual(report[field], [])
        rows = {row['rule']['id']: row for kind in set(expected.values()) for row in report['rows'][kind]['checks']}
        self.assertEqual({name: row['rule']['kind'] for name, row in rows.items()}, expected)
        self.assertEqual({name for name, row in rows.items() if row['truth'] is False}, failed)
        for name, row in rows.items():
            self.assertEqual(row['declaration'], name + '_checked')
            self.assertEqual(row['count'], 1)
            self.assertIs(row['truth'], name not in failed)
            self.assertEqual(row['violations'], int(name in failed))
            self.assertEqual(row['audit'], report['audit'])
            if audit:
                self.assertEqual(row['axioms'], audit['axioms']['ComposerProof.' + row['declaration']])
        return {name: row['instances'][0] for name, row in rows.items()}

    def test_minimal_positive_and_negative_pairs(self):
        base = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts={'x': (60, 67)})
        cases = [
            ('return_0', 'return', base.share('x', source='A', target='B', fields=['pitch']), 60, 61),
            ('motive_0', 'motive', base.develop('x', (0, 1), at=1, transpose=2), 62, 61),
            ('frame_0', 'frame', base.tempo(120).media(fps=24, cues=[('x', 1, 12, 0)]), 60, None),
            ('transition_0', 'transition', base.media(fps=24, edges=[('A', 'B')]), 60, None),
            ('part_downbeat_0_0', 'part_downbeat', base.polymeter('x', meter=(2, 4), bars=1, rhythms=[[1, 1]])
             .require(chord_tone_on_downbeat('x', grid='part')), 60, 61),
            ('relative_0_1', 'relative_transform', base.line('x', transform(
                [Note(60), Note(Relative('degree', 1))], transpose=1)), 61, 62),
        ]
        for name, kind, plan, valid, invalid in cases:
            for pitch, failed in ((valid, set()), (invalid, {name})):
                with self.subTest(rule=name, pitch=pitch):
                    notes = [61 if kind == 'relative_transform' else 60, pitch]
                    if kind == 'part_downbeat':
                        notes.reverse()
                    self.check_matrix(plan, build_score([notes]), ['I', 'I'], {name: kind}, failed)

    def test_section_windows_frame_tolerance_and_transition_events(self):
        plan, score, harmony = _links()
        instances = self.check_matrix(plan, score, harmony, _LINKS, set())
        for name, voice in zip(('return_0', 'motive_0'), score['voices'], strict=True):
            self.assertEqual(instances[name]['source'], voice[:2])
            self.assertEqual(instances[name]['target'], voice[4:])
        cue = instances['frame_0']
        self.assertEqual(cue['event'], score['voices'][0][3]['id'])
        self.assertEqual((cue['actual'], cue['error'], cue['tolerance']), ([75, 2], [1, 2], [1, 2]))
        seam = instances['transition_0']
        self.assertEqual((seam['end'], seam['start']), ([2, 1], [2, 1]))
        self.assertEqual(seam['voices'], [dict(part=part, left=line[1]['id'], right=line[2]['id'], valid=True)
                                          for part, line in zip(plan.data['names'], score['voices'], strict=True)])

    def test_link_parameters(self):
        plan, score, harmony = _links()
        edits = {
            'return_0': ('shares', 0, 'transpose', 3),
            'motive_0': ('motives', 0, 'reverse', False),
            'frame_0': ('media', 'cues', 0, 'tolerance', [49, 100]),
            'transition_0': ('media', 'edges', 0, 1, 'C'),
        }
        self.assertEqual(edits.keys(), _LINKS.keys())
        for name, (*path, key, value) in edits.items():
            with self.subTest(rule=name):
                data = plan.data
                item = data
                for field in path:
                    item = item[field]
                item[key] = value
                self.check_matrix(Plan.restore(data), score, harmony, _LINKS, {name})

    def test_link_score_changes(self):
        plan, score, harmony = _links()
        changes = {'return_0': (0, 5, 63), 'motive_0': (1, 4, 70),
                   'frame_0': (0, 3, None), 'transition_0': (1, 2, 66)}
        self.assertEqual(changes.keys(), _LINKS.keys())
        for name, change in changes.items():
            with self.subTest(rule=name):
                altered = _changed(score, *change)
                instances = self.check_matrix(plan, altered, harmony, _LINKS, {name})
                if name == 'frame_0':
                    self.assertIsNone(instances[name]['event'])
                    self.assertEqual(instances[name]['error'], [1, 2])
                if name == 'transition_0':
                    self.assertEqual([v['valid'] for v in instances[name]['voices']], [True, False])

    def test_independent_downbeats_and_relative_chord_at_harmony_change(self):
        score = build_score([[60, 64, 67, 62], [60, 64, 60, 62],
                             [dict(pitch=None, duration=[2, 1]), dict(pitch=68, duration=[2, 1])]])
        for part, transpose, actual, failed in [
            ('x', 1, score, set()),
            ('y', 1, score, {'part_downbeat_1_2'}),
            ('x', 2, score, {'relative_2_1'}),
            ('x', 1, _changed(score, 0, 2, 60), {'part_downbeat_0_2'}),
            ('x', 1, _changed(score, 2, 1, 67), {'relative_2_1'}),
        ]:
            with self.subTest(part=part, transpose=transpose, failed=failed):
                plan = _grid(part, transpose)
                index = plan.data['names'].index(part)
                beats = [f'part_downbeat_{index}_{bar}' for bar in range(4)]
                expected = dict.fromkeys(beats, 'part_downbeat')
                expected['relative_2_1'] = 'relative_transform'
                instances = self.check_matrix(plan, actual, ['I', 'V'], expected, failed)
                for bar, name in enumerate(beats):
                    beat = instances[name]
                    self.assertEqual((beat['start'], beat['slot']), ([bar, 1], bar // 2))
                    self.assertEqual(beat['event'], actual['voices'][index][bar]['id'])
                self.assertEqual(instances['relative_2_1'],
                                 dict(event=actual['voices'][2][1]['id'], start=[2, 1], end=[4, 1]))
