from copy import deepcopy
from fractions import Fraction
import json
import math
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import wave

from examples.composer_microtonal_peer import PARTCH, database, read_source, verify
from Services.Composer import partch_project, render_partch, verify_partch
from Services.Composer import composer as c
from Services.Composer.microtonal import partch_progression


class PartchProgression(unittest.TestCase):
    def test_seven_limit(self):
        for minimum in (2, 7):
            line = partch_progression(min_steps=minimum)
            self.assertEqual(len(line), 10)
            self.assertEqual(line[0]['root'], 0)
            self.assertEqual(line[-1]['root'], 0)
            self.assertEqual(len({(r['root'], r['index']) for r in line[1:]}), 9)
            self.assertGreaterEqual(sum(r['root'] == r['pitches'][-1] % 72 for r in line), 6)
            for voice in zip(*(r['pitches'][:3] for r in line), strict=True):
                self.assertGreaterEqual(sum(abs(a-b) <= 12 for a, b in zip(voice, voice[1:])), minimum)
            for row in line:
                self.assertEqual(len({p % 72 for p in row['pitches']}), 4)
                for p, hz in zip(row['pitches'], row['hz'], strict=True):
                    self.assertAlmostEqual(hz, 8.175798915643707 * 2 ** (p / 72))

    def test_invalid_constraints(self):
        for options in (dict(min_steps=10), dict(min_steps=True), dict(min_root_positions=-1), dict(count=1)):
            with self.assertRaises(ValueError):
                partch_progression(**options)

    def test_native_project_round_trip_exact_pitch_and_duration(self):
        rows = partch_progression(count=2, min_root_positions=0, min_steps=0)
        durations = [Fraction(1, 3), Fraction(5, 6)]
        project = partch_project(rows, durations=durations, bpm=120)
        version = c.current(project)
        self.assertEqual(verify_partch(version)['durations'], [[1, 3], [5, 6]])
        self.assertEqual(version['spec']['partch']['edo'], 72)
        self.assertEqual(version['spec']['partch']['reference_hz'], 440)
        self.assertEqual(version['spec']['partch']['rows'], rows)
        for voice_index, (voice, events) in enumerate(zip(
                version['score']['voices'], zip(*(row['pitches'] for row in rows), strict=True), strict=True)):
            self.assertEqual([event['duration'] for event in voice], [[1, 3], [5, 6]])
            self.assertEqual([event['source']['degree'] for event in voice], list(events))
            self.assertEqual([event['source']['hz'] for event in voice], [row['hz'][voice_index] for row in rows])
        projected = [event['pitch'] for voice in version['score']['voices'] for event in voice]
        self.assertTrue(all(isinstance(pitch, dict) for pitch in projected))
        with TemporaryDirectory() as directory:
            saved = Path(directory) / 'partch.json'
            c.write_project(project, saved)
            restored = c.read_project(saved)
            restored_version = c.current(restored)
            self.assertEqual(restored_version['score'], version['score'])
            self.assertEqual(restored_version['spec'], version['spec'])
            self.assertEqual(verify_partch(restored_version), verify_partch(version))

    def test_native_render_uses_partch_frequency_and_exact_length(self):
        rows = partch_progression(count=2, min_root_positions=0, min_steps=0)
        durations = [Fraction(1, 2), Fraction(3, 4)]
        version = c.current(partch_project(rows, durations=durations, bpm=120))
        with TemporaryDirectory() as directory:
            report = render_partch(version, directory)
            self.assertGreater(report['sample_rate'], 0)
            with wave.open(str(Path(directory) / 'native-1.wav'), 'rb') as audio:
                self.assertEqual(audio.getframerate(), report['sample_rate'])
                self.assertEqual(audio.getnframes(), round(sum(durations) * 60 * report['sample_rate'] / 120))
            self.assertEqual(len(report['pitches']), 8)
            for entry in report['pitches']:
                self.assertLessEqual(abs(entry['error_cents']), 1)
                self.assertAlmostEqual(entry['target_hz'], 440 * 2 ** ((entry['degree'] - 414) / 72))

    def test_exchange_and_delivery_keep_native_source(self):
        from Services.Composer import release
        import zipfile
        rows = partch_progression(count=2, min_root_positions=0, min_steps=0)
        project = partch_project(rows, durations=[1, 3])
        version = c.current(project)
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'piece.zip'
            release.package(project, path, inputs={'count': 2})
            release.replay(path, None)
            with zipfile.ZipFile(path) as archive:
                self.assertIn('native_audio.py', archive.namelist())
                self.assertEqual(json.loads(archive.read('tuning.json')), verify_partch(version))
                reports = json.loads(archive.read('projection.json'))
                for fmt in ('midi', 'musicxml', 'lilypond'):
                    self.assertIn('native_tuning', reports[fmt]['losses'])
                    self.assertEqual(reports[fmt], c.exchange(version, fmt)[1])

    @unittest.skipUnless(os.environ.get('COMPOSER_SOUNDFONT'), 'requires rendering tools')
    def test_render_both_tunings(self):
        from Services.Composer.render import render
        rows = partch_progression(count=2, min_root_positions=0, min_steps=0)
        with TemporaryDirectory() as directory:
            report = render(partch_project(rows), directory, os.environ['COMPOSER_SOUNDFONT'])
            self.assertEqual(report['full_score']['projection'], '12-EDO-nearest-ties-up')
            self.assertTrue((Path(directory) / report['native']['mix']).is_file())
            self.assertEqual(len(report['native']['pitches']), 8)

    def test_native_tampering_is_detected(self):
        rows = partch_progression(count=2, min_root_positions=0, min_steps=0)
        version = c.current(partch_project(rows, durations=[Fraction(1, 3), Fraction(2, 3)]))
        changed = deepcopy(version)
        changed['spec']['partch']['durations'][0] = [1, 2]
        with self.assertRaisesRegex(ValueError, 'Partch .* disagrees'):
            verify_partch(changed)
        changed = deepcopy(version)
        changed['score']['voices'][0][0]['source']['degree'] += 1
        with self.assertRaisesRegex(ValueError, 'Partch score disagrees'):
            verify_partch(changed)

    @unittest.skipUnless(os.environ.get('PARTCH_DB') and os.environ.get('PARTCH_REPORT'), 'requires S5 peer run')
    def test_native_report(self):
        intervals, _ = database(read_source(Path(os.environ['PARTCH_DB']), PARTCH))
        report = json.loads(Path(os.environ['PARTCH_REPORT']).read_bytes())
        self.assertEqual(set(report['cases']), {'default', 'max_two_skips'})
        for name, case in report['cases'].items():
            for engine in ('musiclib', 'oz'):
                rows = case[engine]
                checked = verify(rows, intervals)
                self.assertEqual(checked, case['summary'][engine])
                if name == 'max_two_skips':
                    self.assertLessEqual(max(checked['upper_skips']), 2)
                for mutation in ('frequency', 'pitch', 'repeat', 'crossing', 'endpoint'):
                    changed = deepcopy(rows)
                    if mutation == 'frequency':
                        changed[1]['hz'][1] *= 1.01
                    elif mutation == 'pitch':
                        changed[3]['pitches'][0] += 1
                    elif mutation == 'repeat':
                        changed[3] = changed[2]
                    elif mutation == 'crossing':
                        changed[4]['pitches'].reverse()
                        changed[4]['hz'].reverse()
                    else:
                        changed[-1]['root'] = 19
                    with self.assertRaises(ValueError, msg=mutation):
                        verify(changed, intervals)
