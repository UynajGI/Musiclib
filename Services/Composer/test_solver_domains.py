from fractions import Fraction
from itertools import product
import unittest

from Services.Composer import (
    Note, Plan, bass_on_root, chord_tone_on_downbeat, music_rule, solve,
)
from Services.Composer import composer as c


ORDERS = ('smallest_domain', 'left_to_right', 'harmony_first', 'segmented', 'melody_first')


def score_key(row):
    voices = tuple(tuple((c._midi_pitch(e['pitch']), Fraction(*e['duration'])) for e in line)
                   for line in row.score['voices'])
    return voices, tuple(row.harmony)


def enumerate_duets():
    triads = {'I': (0, 4, 7), 'V': (7, 11, 2)}
    openings = [((k, 2),) for k in (60, 62, 64)] + [((k, 1), (64, 1)) for k in (60, 62)]
    for opening, bass, first, last in product(openings, (48, 55), triads, triads):
        if bass % 12 != triads[first][0] or 48 % 12 != triads[last][0]:
            continue
        if opening[0][0] % 12 not in triads[first] or 67 % 12 not in triads[last]:
            continue
        lead = opening + ((67, 2),)
        intervals = [k - bass for k, _ in opening] + [67 - 48]
        if not set(intervals) <= {7, 12, 16, 19}:
            continue
        pitches = [k for k, _ in lead]
        tonic = Fraction(1, 3) * sum(k != 60 for k in pitches)
        motion = Fraction(2, 5) * sum(b - a not in (3, 5) for a, b in zip(pitches, pitches[1:]))
        yield ((lead, ((bass, 2), (48, 2))), (first, last)), (tonic, motion)


class SolverDomains(unittest.TestCase):
    def check_domain(self, plan, expected):
        optimum = min(expected.values(), default=None)
        best = {key for key, objective in expected.items() if objective == optimum}
        for order, propagate in product(ORDERS, (False, True)):
            with self.subTest(order=order, propagate=propagate):
                result = solve(plan, order=order, propagate=propagate, max_solutions=None)
                self.assertEqual(result.record['stop'], 'exhausted')
                self.assertEqual(result.record['unexplored'], [])
                self.assertEqual(result.record['status'], 'optimal_in_domain' if expected else 'infeasible_in_domain')
                self.assertEqual(result.feasible, bool(expected))
                self.assertEqual(len(result.candidates), len(expected))
                self.assertEqual({score_key(row): (row.cost, row.objective) for row in result.candidates},
                                 {key: (sum(obj), obj) for key, obj in expected.items()})
                self.assertEqual({score_key(row) for row in result.best_explored}, best)

    def test_rhythm_pitch_and_harmony(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1), ('B', 1)],
                    parts={'lead': (60, 67), 'bass': (48, 55)})
        plan = plan.rhythm_map('lead', [
            [[Note([60, 62, 64], 2)], [Note([60, 62]), Note(64)]],
            [[Note(67, 2)]],
        ])
        plan = plan.line('bass', [Note([48, 55], 2), Note(48, 2)])
        plan = plan.harmony(['I', 'V']).require(bass_on_root()).require(chord_tone_on_downbeat('lead'))
        plan = plan.require(music_rule('spacing', 'vertical', 'lead', 'bass', allowed=[7, 12, 16, 19]))
        plan = plan.prefer(music_rule('tonic', 'pitch', 'lead', allowed=[60]), Fraction(1, 3))
        plan = plan.prefer(music_rule('steps', 'melodic', 'lead', allowed=[3, 5]), Fraction(2, 5))
        costs = dict(enumerate_duets())
        self.assertEqual(len(costs), 4)
        with self.subTest(objective='sum'):
            self.check_domain(plan, {key: (sum(terms),) for key, terms in costs.items()})
        with self.subTest(objective='lexicographic'):
            self.check_domain(plan.prioritize('tonic', 'steps'), costs)

    def test_shared_pitch_conflicts_with_required_motion(self):
        plan = Plan(key='C major', meter=(1, 4), sections=[('A', 1), ('B', 1)], parts={'lead': (60, 61)})
        plan = plan.require(music_rule('step', 'melodic', 'lead', allowed=[-1, 1]))
        for transpose, count in ((0, 0), (1, 1)):
            with self.subTest(transpose=transpose):
                shared = plan.share('lead', source='A', target='B', fields=['pitch'], transpose=transpose)
                expected = {}
                for a, b in product((60, 61), repeat=2):
                    if b == a + transpose and abs(a - b) == 1:
                        lead = ((a, 1), (b, 1))
                        expected[(lead,), ('I', 'I')] = (0,)
                self.assertEqual(len(expected), count)
                self.check_domain(shared, expected)
