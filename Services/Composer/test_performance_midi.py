from copy import deepcopy
from fractions import Fraction
from io import BytesIO
import unittest

import mido

from Services.Composer import Note, Plan, current, exchange, keyboard_reduction, performance_midi, solve


def piano():
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'r': (60, 72), 'l': (43, 48)})
    plan = plan.line('r', [Note(60), Note(60), Note(64), Note(67)])
    plan = plan.line('l', [Note(48, 2), Note(43, 2)])
    return plan.tempo(60).ensemble({p: dict(instrument='piano', player='solo', hand=h)
                                    for p, h in [('r', 'right'), ('l', 'left')]})


def commit(plan):
    result = solve(plan, max_solutions=1)
    return current(result.select(result.candidates[0]).commit())


class PerformanceMidi(unittest.TestCase):
    def test_pedal_timing_velocity_and_retrigger(self):
        plan = piano().perform(seed=7, jitter_ms=23, tempi=[(2, 120)], velocity={'r': 90},
                               sustain={'solo': [('1/2', 2), (2, '7/2')]})
        version = commit(plan)
        payload, report = performance_midi(version)
        self.assertEqual(performance_midi(version), (payload, report))
        midi = mido.MidiFile(file=BytesIO(payload))
        self.assertAlmostEqual(midi.length, 3)
        self.assertEqual([m.tempo for m in midi.tracks[0] if m.type == 'set_tempo'], [1000000, 500000])
        evidence = version['spec']['generator']['evidence']
        self.assertEqual(evidence['sustain']['solo'], [[[1, 2], [2, 1]], [[2, 1], [11, 4]]])
        expected = [(Fraction(*e['start']), e['velocity']) for e in evidence['performance'] if e['voice'] == 0]
        pedals = [[], []]
        actual = []
        t = 0
        for msg in midi:
            t += msg.time
            if msg.type == 'control_change':
                self.assertEqual(msg.control, 64)
                pedals[msg.channel].append((round(t, 6), msg.value))
            if msg.type == 'note_on' and msg.channel == 0:
                actual.append((t, msg.velocity))
        for events in pedals:
            self.assertEqual(events, [(0.5, 127), (2, 0), (2, 127), (2.75, 0)])
        for (time, v), (onset, velocity) in zip(actual, expected, strict=True):
            self.assertEqual(v, velocity)
            self.assertLessEqual(abs(time-float(onset)), float(Fraction(*report['max_error_us']))/1e6+1e-12)
        self.assertEqual([m.type for m in midi.tracks[1] if m.type.startswith('note_')], ['note_on', 'note_off']*4)
        self.assertIn('sustain_pedal', exchange(version, 'midi')[1]['losses'])
        reduced, _ = keyboard_reduction(plan, version['score'], player='new')
        self.assertEqual(reduced.data['performance']['sustain']['new'], plan.data['performance']['sustain']['solo'])
        bad = deepcopy(version)
        bad['spec']['generator']['evidence']['sustain']['solo'] = []
        with self.assertRaisesRegex(ValueError, 'evidence'):
            performance_midi(bad)

    def test_delivery_recomputes_performance_track(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from zipfile import ZipFile
        from Services.Composer.release import package, replay
        result = solve(piano().perform(seed=1, sustain={'solo': [(0, 4)]}), max_solutions=1)
        project = result.select(result.candidates[0]).commit()
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / 'piano.zip'
            package(project, target)
            self.assertIn('performance.mid', replay(target, None)['reconstructed'])
            with ZipFile(target) as archive:
                self.assertEqual(archive.read('performance.mid'), performance_midi(current(project))[0])

    def test_independent_players_cannot_share_incompatible_pedals(self):
        source = piano().ensemble({part: dict(instrument='piano', player=part, hand=hand)
                                   for part, hand in [('r', 'right'), ('l', 'left')]})
        plan = source.perform(seed=2, sustain={'r': [(0, 1)], 'l': [(2, 4)]})
        version = commit(plan)
        with self.assertRaisesRegex(ValueError, 'single shared pedal'):
            keyboard_reduction(plan, version['score'])
        unified = source.perform(seed=2, sustain={'r': [(0, 1)], 'l': [(0, 1)]})
        reduced, _ = keyboard_reduction(unified, commit(unified)['score'])
        self.assertEqual(reduced.data['performance']['sustain'], {'piano': [[[0, 1], [1, 1]]]})
        self.assertEqual(len(performance_midi(commit(reduced))[1]['tracks']), 2)

    def test_controls_outside_domain(self):
        for spans in ([(1, 1)], [(0, 2), (1, 3)], [(-1, 2)], [(3, 5)], []):
            with self.assertRaisesRegex(ValueError, 'sustain'):
                piano().perform(seed=0, sustain={'solo': spans})
        with self.assertRaisesRegex(ValueError, 'pedal'):
            piano().perform(seed=0, sustain={'other': [(1, 2)]})
        with self.assertRaisesRegex(ValueError, 'performance settings'):
            performance_midi(commit(piano()))
        plan = piano().perform(seed=0, sustain={'solo': [(0, '1/100000')]})
        with self.assertRaisesRegex(ValueError, 'resolution'):
            performance_midi(commit(plan))
