from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

import mido

from Services.Composer import Note, Plan, Rest, current, exchange, keyboard_reduction, performance_midi, solve
from Services.Composer import composer as c, release


def piano():
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'r': (60, 72), 'l': (43, 48)})
    plan = plan.line('r', [Note(60), Note(60), Note(64), Note(67)])
    plan = plan.line('l', [Note(48, 2), Note(43, 2)])
    return plan.tempo(60).ensemble({p: dict(instrument='piano', player='solo', hand=h)
                                    for p, h in [('r', 'right'), ('l', 'left')]})


def pedal_duo(technique):
    plan = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'p': (48, 48), 'v': (60, 60)})
    plan = plan.line('p', [Note(48, 4)]).line('v', [Note(60), Rest(1), Note(60, 2)])
    plan = plan.ensemble({'p': dict(instrument='piano', player='keys', hand='left'),
                          'v': dict(instrument='violin', player='solo', technique=technique)})
    plan = plan.perform(seed=3, tempi=[(2, 120)], sustain={'keys': [(0, 2), (2, 4)]}, velocity={'v': 93})
    result = solve(plan, max_solutions=1)
    return result.select(result.candidates[0]).commit()


def replay_files(project, files):
    outputs = {name: payload for name, payload in files.items() if name != 'manifest.json'}
    outputs['manifest.json'] = c.canonical(c.package_manifest(project, outputs))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'duo.zip'
        with ZipFile(path, 'w') as archive:
            for name, payload in outputs.items():
                archive.writestr(name, payload)
        return release.replay(path, None)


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
        self.assertEqual(sha256(payload).hexdigest(), '5b6c436be6bd62d42d81d3b73cce0da6e68d64a62a710a4952bae315874dd7a7')
        self.assertEqual(report, dict(ppqn=9600, end_tick=38400, max_error_us=[125, 6], tempo_changes=1,
                                      tracks=[dict(part=p, port=0, channel=i, pedal_intervals=2)
                                              for i, p in enumerate(('r', 'l'))],
                                      score_sha256=version['spec']['generator']['evidence']['score_sha256']))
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

    def test_pizzicato_retrigger_and_instrument_change(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60), 'y': (62, 62)})
        base = base.line('x', [Note(60), Note(60), Rest(1), Note(60)]).line('y', [Rest(2), Note(62), Rest(1)])
        base = base.ensemble({'x': dict(player='solo', instrument='violin', technique='pizzicato', change_ms=0),
                              'y': dict(player='solo', instrument='flute', technique='flutter')})
        version = commit(base.perform(seed=3, tempi=[(2, 120)]))
        ordinary, losses = exchange(version, 'midi')
        payload, report = performance_midi(version)
        self.assertEqual(exchange(version, 'midi')[0], ordinary)
        self.assertIn('technique', losses['losses'])
        self.assertEqual([m.program for t in mido.MidiFile(file=BytesIO(ordinary)).tracks
                          for m in t if m.type == 'program_change'], [40, 73])
        self.assertEqual(report['techniques'], [
            dict(part='x', instrument='violin', technique='pizzicato', base_program=40, program=45, status='mapped'),
            dict(part='y', instrument='flute', technique='flutter', base_program=73, program=None, status='unmapped')])
        midi = mido.MidiFile(file=BytesIO(payload))
        messages = [[], []]
        tick = 0
        for msg in mido.merge_tracks(midi.tracks):
            tick += msg.time
            if not msg.is_meta:
                messages[msg.channel].append((tick, msg.type, getattr(msg, 'program', None)))
        self.assertEqual(messages[0], [
            (0, 'program_change', 40), (0, 'program_change', 45), (0, 'note_on', None),
            (9600, 'note_off', None), (9600, 'note_on', None),
            (19200, 'note_off', None), (19200, 'program_change', 40),
            (28800, 'program_change', 45), (28800, 'note_on', None),
            (38400, 'note_off', None), (38400, 'program_change', 40)])
        self.assertEqual(messages[1], [(0, 'program_change', 73), (19200, 'note_on', None), (28800, 'note_off', None)])

    def test_pizzicato_requires_strings_family(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        base = base.line('x', [Note(60, 4)]).perform(seed=1)
        model = base.ensemble({'x': 'violin'}).data['ensemble']['x']['model']
        for family, name, expected in [('woodwind', 'violin', [73]), ('strings', 'solo', [43, 45, 43])]:
            with self.subTest(family=family):
                registry = {name: dict(model, family=family, program=expected[0])}
                assignment = {'x': dict(instrument=name, technique='pizzicato')}
                payload, report = performance_midi(commit(base.ensemble(assignment, registry=registry)))
                track = mido.MidiFile(file=BytesIO(payload)).tracks[1]
                self.assertEqual([m.program for m in track if m.type == 'program_change'], expected)
                self.assertEqual(report['techniques'][0]['program'], 45 if family == 'strings' else None)

    def test_legacy_orchestra_pizzicato_and_unmapped_technique(self):
        base = Plan(key='C major', meter=(4, 4), sections=[('A', 1)], parts={'x': (60, 60)})
        base = base.line('x', [Rest(1), Note(60, 2), Rest(1)]).perform(seed=1)
        for desk, technique, programs in [('cello', 'pizzicato', [42, 45, 42]), ('viola', 'mute', [41])]:
            with self.subTest(desk=desk):
                payload, report = performance_midi(commit(base.orchestrate({'x': (desk, technique)})))
                track = mido.MidiFile(file=BytesIO(payload)).tracks[1]
                self.assertEqual([m.program for m in track if m.type == 'program_change'], programs)
                self.assertEqual(report['techniques'][0]['status'], 'mapped' if len(programs) > 1 else 'unmapped')

    def test_delivery_recomputes_performance_track(self):
        result = solve(piano().perform(seed=1, sustain={'solo': [(0, 4)]}), max_solutions=1)
        project = result.select(result.candidates[0]).commit()
        with TemporaryDirectory() as tmp:
            target = Path(tmp) / 'piano.zip'
            release.package(project, target)
            self.assertIn('performance.mid', release.replay(target, None)['reconstructed'])
            with ZipFile(target) as archive:
                self.assertEqual(archive.read('performance.mid'), performance_midi(current(project))[0])

    def test_replay_pedal_before_technique_mapping(self):
        base = release.freeze(pedal_duo('ordinary'))
        legacy = {name: base[name] for name in ('performance.json', 'performance.mid')}
        self.assertEqual(sha256(legacy['performance.mid']).hexdigest(),
                         '4d19628e3c50aecdc6f41bd10418c0492d4f6e15a40cd77a171bbdda64683971')
        for technique in ('pizzicato', 'mute'):
            with self.subTest(technique=technique):
                project = pedal_duo(technique)
                files = release.freeze(project)
                self.assertEqual(files['score.json'], base['score.json'])
                self.assertIn(b'"techniques"', files['performance.json'])
                self.assertEqual(files['performance.mid'] == legacy['performance.mid'], technique == 'mute')
                for outputs in (files, files | legacy):
                    self.assertEqual(replay_files(project, outputs)['status'], 'package-integrity-passed')
                program = release._program_files({}, None)
                with self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                    replay_files(project, files | program | legacy)

    def test_reject_mixed_and_modified_performance_outputs(self):
        base = release.freeze(pedal_duo('ordinary'))
        project = pedal_duo('pizzicato')
        files = release.freeze(project)
        midi, report = 'performance.mid', 'performance.json'
        for changes in ({midi: base[midi]}, {report: base[report]},
                        {midi: base[midi] + b'x', report: base[report]},
                        {midi: base[midi], report: base[report] + b' '},
                        {midi: base[midi], report: base[report].replace(b'38400', b'38401')},
                        {report: files[report].replace(b'"program":45', b'"program":46')}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                replay_files(project, files | changes)
        for missing in ((midi,), (report,), (midi, report)):
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, 'reconstruction mismatch'):
                replay_files(project, {k: v for k, v in files.items() if k not in missing})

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
