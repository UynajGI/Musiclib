from copy import deepcopy
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from Services.Composer import (Grammar, Note, Plan, Rest, chord_tone_on_downbeat, evidence_coverage,
                               read_project, recheck, restore_selection, solve, verify_plan, write_project)


SECTIONS = ('question', 'variation', 'answer')
THEMES = ((64, 69, 62, 67), (67, 69, 65, 67))
ANCHORS = ((3, 0), (0, 3), (2, 4), (1, 5))
EARLY = ('1/2', '1/3', '1/3', '1/3', '3/2', 1)
LATE = ('3/2', '1/3', '1/3', '1/3', '1/2', 1)
GRAMMAR = Grammar(4, {
    'bar': [(1, 'C(1) tail', {'section': 'question'}),
            (3, 'C(1/2) triplet X(3/2) X(1)', {'section': 'variation'}),
            (1, 'C(3/2) triplet X(1/2) X(1)', {'section': 'variation'}),
            (1, 'C(1) S(1) R(1/2) C(3/2)', {'section': 'answer'})],
    'tail': [(1, 'S(1) tail'), (1, 'S(1)')],
    'triplet': [(1, 'X(1/3) A(1/3) X(1/3)')],
}, depth=4, max_events=6, distance=(1,), version='period-1')


def composition():
    plan = Plan(key='C major', meter=(4, 4), sections=[(s, 1) for s in SECTIONS], parts={'lead': (59, 71)})
    plan = plan.propose('lead', GRAMMAR, hard=True).require(chord_tone_on_downbeat('lead'))
    for section, count in zip(SECTIONS, (4, 6, 3), strict=True):
        plan = plan.density('lead', section, minimum=count, maximum=count)
    plan = plan.contour('lead', 'question', peak=1).sequence('lead', (0, 2), step=-2, copies=1)
    plan = plan.period('lead', 'question', 'answer', motive=2)
    return plan.develop('lead', (0, 4), at=4, anchors=ANCHORS)


def complete(plan, theme, rhythm):
    given = [Note(pitch, id=f'theme-{i}') for i, pitch in enumerate(theme)]
    return plan.rhythm_map('lead', [[given], [rhythm], [(1, 1, Rest('1/2'), '3/2')]])


def midi(event):
    pitch = event['pitch']
    if pitch is None:
        return None
    natural = dict(C=0, D=2, E=4, F=5, G=7, A=9, B=11)
    return 12 * (pitch['octave'] + 1) + natural[pitch['letter']] + pitch['alter']


class PhraseWorkflow(unittest.TestCase):
    def select(self, plan):
        result = solve(plan, seed=17, max_solutions=1)
        self.assertTrue(result.feasible, result.record['status'])
        return result.select(result.candidates[0])

    def check_score(self, version, shift):
        frozen = version['spec']['generator']
        plan = Plan.restore(frozen['plan'])
        score, harmony = version['score'], frozen['harmony']
        report = verify_plan(plan, score, harmony)
        self.assertEqual(report['status'], 'passed')
        self.assertEqual(report, frozen['evidence'])
        self.assertEqual([d['attacks'] for d in report['densities']], [4, 6, 3])
        line, = score['voices']
        question, variation, answer = line[:4], line[4:10], line[10:]
        for bar, (section, events, trace) in enumerate(zip(SECTIONS, (question, variation, answer),
                                                           report['grammar'], strict=True)):
            row, = trace['matches']
            self.assertEqual(trace['bar'], bar)
            self.assertIn(row, GRAMMAR.expand(context={'section': section}))
            beat = 4 * bar
            for event, (role, duration) in zip(events, row['events'], strict=True):
                self.assertEqual(event['duration'], duration)
                self.assertEqual(event['pitch'] is None, role == 'R')
                mapped = frozen['mapping']['p:' + event['id']]
                self.assertEqual(Fraction(*mapped['onset']), beat)
                beat += Fraction(*event['duration'])
                self.assertEqual(Fraction(*mapped['end']), beat)
            self.assertEqual(beat, 4 * (bar + 1))
            self.assertIn(midi(events[0]) % 12, (0, 4, 7))
        q, v, a = (list(map(midi, events)) for events in (question, variation, answer))
        self.assertEqual(q[2:], [q[0] - 2, q[1] - 2])
        self.assertGreater(q[1], max(q[0], *q[2:]))
        self.assertEqual(q[-1], 67)
        self.assertEqual(a, [*q[:2], None, 60])
        self.assertEqual([v[0], v[3], v[4], v[5]], [q[i] + shift for i in (3, 0, 2, 1)])
        self.assertEqual(v[3] - v[2], 1)
        coverage = evidence_coverage(plan, score, harmony)
        link, = [r for r in coverage['rules'] if r['rule']['kind'] == 'motive'
                 and 'anchors' in r['rule']['parameters']]
        self.assertTrue(link['truth'])
        instance, = link['instances']
        self.assertEqual(instance['source'], question)
        self.assertEqual(instance['target'], variation)
        self.assertEqual(instance['anchors'], [[question[i]['id'], variation[j]['id']] for i, j in ANCHORS])
        self.assertEqual(instance['free'], [variation[1]['id'], variation[2]['id']])
        self.assertEqual(''.join(role for role, _ in report['grammar'][1]['matches'][0]['events']), 'CXAXXX')
        return question, variation, answer

    def test_empty_score_and_bounded_contextual_expansion(self):
        plan = composition()
        self.assertFalse(plan.data['lines'] or plan.data['rhythms'])
        rows = [GRAMMAR.expand(context={'section': section}) for section in SECTIONS]
        self.assertEqual(list(map(len, rows)), [1, 2, 1])
        self.assertEqual(rows[0][0]['tree'], [['bar', 0, 0], ['tail', 0, 1], ['tail', 0, 2], ['tail', 1, 3]])
        self.assertEqual([r['probability'] for r in rows[1]], [[3, 4], [1, 4]])
        for alternatives in rows:
            for row in alternatives:
                self.assertEqual(sum(Fraction(*d) for _, d in row['events']), 4)
                self.assertLessEqual(len(row['events']), GRAMMAR.max_events)
                self.assertTrue(all(depth < GRAMMAR.depth for _, _, depth in row['tree']))
        with self.assertRaisesRegex(ValueError, 'depth'):
            replace(GRAMMAR, depth=3).expand(context={'section': 'question'})
        with self.assertRaisesRegex(ValueError, 'length_or_events'):
            replace(GRAMMAR, max_events=5).expand(context={'section': 'variation'})
        project = self.select(plan).commit()
        self.check_score(project['versions'][0], 0)

    def test_replace_theme_and_rewrite_only_the_variation(self):
        for theme in THEMES:
            with self.subTest(theme=theme), TemporaryDirectory() as folder:
                path = Path(folder) / 'period.json'
                write_project(self.select(complete(composition(), theme, EARLY)).commit(), path)
                project = read_project(path)
                selected = restore_selection(project)
                edit = selected.reopen(part='lead', beats=(4, 8), fields=['rhythm'])
                edit = complete(edit, theme, LATE).develop('lead', (0, 4), at=4, anchors=ANCHORS,
                                                          transpose=-3, replace=True)
                self.select(edit).commit(project)
                write_project(project, path)
                parent, child = read_project(path)['versions']
                self.assertEqual(child['parent'], parent['version_id'])
                q, v, a = self.check_score(parent, 0)
                self.assertEqual(tuple(map(midi, q)), theme)
                self.assertEqual([e['id'] for e in q], [f'theme-{i}' for i in range(4)])
                new_q, new_v, new_a = self.check_score(child, -3)
                self.assertEqual((new_q, new_a), (q, a))
                for events, rhythm in ((v, EARLY), (new_v, LATE)):
                    self.assertEqual([Fraction(*e['duration']) for e in events], list(map(Fraction, rhythm)))
                self.assertEqual(recheck(edit, child['score'], selected.candidate.harmony)['report'],
                                 child['spec']['generator']['evidence'])

    def test_conflicts_and_tampering(self):
        plan = composition()
        for conflict in (complete(plan, THEMES[0], (1, 1, 1, 1)),
                         complete(plan, (64, 69, 65, 67), EARLY),
                         plan.density('lead', 'variation', minimum=5, maximum=5)):
            result = solve(conflict, seed=17, max_solutions=1)
            self.assertFalse(result.feasible)
            self.assertEqual(result.record['status'], 'infeasible_in_domain')
        selected = self.select(complete(plan, THEMES[0], EARLY))
        edit = selected.reopen(part='lead', beats=(4, 8), fields=['rhythm'])
        for index, kind in ((6, 'grammar'), (8, 'motive'), (13, 'edit_lock')):
            with self.subTest(kind=kind):
                score = deepcopy(selected.candidate.score)
                score['voices'][0][index]['pitch']['alter'] += 1
                report = verify_plan(edit, score, selected.candidate.harmony)
                self.assertIn(kind, {issue['kind'] for issue in report['violations']})
                self.assertEqual(recheck(edit, score, selected.candidate.harmony)['report'], report)
