from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import Grammar, Plan, audit_generator, build_score
from examples.composer_rule_matrix import rule_matrix


_KINDS = {
    'grammar_0': 'grammar', 'grammar_1': 'grammar', 'phrase_0': 'phrase', 'contour_0': 'contour',
    'texture_0': 'texture', 'texture_1': 'texture', 'texture_2': 'texture', 'texture_3': 'texture',
    'pattern_0': 'pattern', 'layers_0': 'sounding_parts', 'density_0': 'attack_count',
}


def _structure():
    lines = {
        'top': [72, 76, 72, 76],
        'support': [48, None, None, None],
        'bass': [dict(pitch=36, duration=[2, 1]), 36, 36],
        'silent': [None] * 4,
        'phrase': [67, 62, 60, 64],
        'inner': [None, 55, 55, None],
    }
    plan = Plan(key='C major', meter=(2, 4), sections=[('before', 1), ('A', 2), ('after', 1)],
                parts={part: (36, 84) for part in lines})
    plan = plan.require(Grammar.bar(2, [(1, 'C(2)'), (1, 'C(1) C(1)')]), part='bass', section='A')
    plan = plan.phrase('phrase', 'A', Grammar.bar(4, [(1, 'C(1) S(1) X(1) X(1)')]))
    plan = plan.contour('phrase', 'A', peak=2, ending=3)
    plan = plan.texture('top', 'A', 'melody', pattern=[1, 2]).texture('support', 'A', 'accompaniment')
    plan = plan.texture('bass', 'A', 'bass').texture('silent', 'A', 'silent')
    plan = plan.layers('A', minimum=3, maximum=4).density('inner', 'A', minimum=2, maximum=3)
    score = build_score([[84, 84, *line, 84, 84] for line in lines.values()])
    return plan, score, ['I'] * 4


class StructureMatrix(unittest.TestCase):
    def setUp(self):
        self.plan, self.score, self.harmony = _structure()

    def check_matrix(self, plan, score, failed):
        args = plan, score, self.harmony
        audit = None
        if root := os.environ.get('COMPOSER_LEAN_ROOT'):
            with TemporaryDirectory() as directory:
                audit = audit_generator(*args, Path(directory) / 'Structure.lean', Path(root))
        report = rule_matrix(*args, audit=audit)
        self.assertEqual(report['compliance'], 'failed' if failed else 'passed', report['violations'])
        self.assertEqual(report['audit'], 'external_report_checked' if audit else 'pending')
        self.assertEqual(report['rows']['attack_count']['scope'], ['score'])
        for field in ('missing', 'unmapped_rules', 'unlinked_declarations', 'unlinked_scope'):
            self.assertEqual(report[field], [])
        rows = {c['rule']['id']: c for row in report['rows'].values() for c in row['checks']}
        self.assertEqual({name for name, row in rows.items() if row['truth'] is False}, failed)
        for name, kind in _KINDS.items():
            row = rows[name]
            self.assertEqual(row['rule']['kind'], kind)
            self.assertEqual(row['declaration'], name + '_checked')
            self.assertEqual(row['count'], 4 if name == 'layers_0' else 1)
            self.assertIs(row['truth'], name not in failed)
            self.assertEqual(row['violations'], int(name in failed))
            self.assertEqual(row['audit'], report['audit'])
            if audit:
                self.assertEqual(row['axioms'], audit['axioms']['ComposerProof.' + row['declaration']])
        return rows

    def test_section_and_bar_boundaries(self):
        rows = self.check_matrix(self.plan, self.score, set())
        voices = dict(zip(self.plan.data['names'], self.score['voices'], strict=True))
        for index, events in enumerate((voices['bass'][2:3], voices['bass'][3:5])):
            row = rows[f'grammar_{index}']
            self.assertEqual(row['rule']['parameters']['bar'], index + 1)
            self.assertEqual(row['instances'][0]['events'], events)
        for name in ('phrase_0', 'contour_0', 'pattern_0', 'texture_0', 'texture_1', 'texture_2', 'texture_3'):
            row = rows[name]
            part = row['rule']['parameters']['part']
            self.assertEqual(row['instances'], [dict(start=[2, 1], end=[6, 1], events=voices[part][2:-2])])
        self.assertEqual(rows['layers_0']['instances'], [
            dict(start=[t, 1], end=[t + 1, 1], count=n) for t, n in enumerate((4, 4, 4, 3), 2)
        ])
        self.assertEqual(rows['density_0']['instances'][0]['attacks'], 2)

    def test_independent_parameters(self):
        changes = {
            'grammar_0': ('grammars', 0, dict(productions={'bar': [[1, 'C(1) C(1)']]})),
            'grammar_1': ('grammars', 0, dict(productions={'bar': [[1, 'C(2)']]})),
            'phrase_0': ('phrases', 0, dict(productions={'bar': [[1, 'C(1) C(1) X(1) X(1)']]})),
            'contour_0': ('contours', 0, dict(ending=4)),
            'texture_0': ('textures', 0, dict(role='bass')),
            'texture_1': ('textures', 1, dict(role='silent')),
            'texture_2': ('textures', 2, dict(role='melody')),
            'texture_3': ('textures', 3, dict(role='accompaniment')),
            'pattern_0': ('textures', 0, dict(pattern=[1, 3])),
            'layers_0': ('layers', 0, dict(minimum=4)),
            'density_0': ('densities', 0, dict(minimum=3)),
        }
        self.assertEqual(changes.keys(), _KINDS.keys())
        for name, (group, index, change) in changes.items():
            with self.subTest(rule=name):
                data = self.plan.data
                item = data[group][index]
                item.get('grammar', item).update(change)
                self.check_matrix(Plan.restore(data), self.score, {name})

    def test_independent_score_changes(self):
        changes = {
            'grammar_0': ('bass', 2, None),
            'grammar_1': ('bass', 3, None),
            'phrase_0': ('phrase', 2, 65),
            'contour_0': ('phrase', 5, 65),
            'texture_0': ('top', 2, 60),
            'texture_1': ('support', 2, None),
            'texture_2': ('bass', 2, 60),
            'texture_3': ('silent', 5, 55),
            'pattern_0': ('top', 5, 77),
            'layers_0': ('inner', 2, 55),
            'density_0': ('inner', 4, None),
        }
        self.assertEqual(changes.keys(), _KINDS.keys())
        for name, (part, index, pitch) in changes.items():
            with self.subTest(rule=name):
                score = deepcopy(self.score)
                event = score['voices'][self.plan.data['names'].index(part)][index]
                event['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
                self.check_matrix(self.plan, score, {name})
