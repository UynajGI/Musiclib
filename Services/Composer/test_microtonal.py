from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import wave

from examples.composer_microtonal_peer import PARTCH, database, read_source, verify
from Services.Composer import partch_project, render_partch, verify_partch
from Services.Composer import acceptance, composer as c
from Services.Composer.microtonal import PARTCH_DECLARATIONS, partch_certificate, partch_progression, rewrite_partch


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

    def test_complete_partial_degrees(self):
        fixed = [[418, None, 383, 288], [None, 402, None, 307], [None, 402, None, 288]]
        rows = partch_progression(count=3, min_root_positions=3, min_steps=0, fixed=fixed)
        native = verify_partch(c.current(partch_project(rows)))
        self.assertEqual(native['root_positions'], 3)
        for row, pins in zip(native['rows'], fixed, strict=True):
            for degree, expected in zip(row['pitches'], pins, strict=True):
                if expected is not None:
                    self.assertEqual(degree, expected)

    def test_impossible_fixed_positions_and_invalid_shapes(self):
        for fixed in ([], [[None] * 3] * 10, [[True, None, None, None]] * 10, [None] * 10):
            with self.assertRaisesRegex(ValueError, 'fixed Partch'):
                partch_progression(fixed=fixed)
        free = [[None] * 4 for _ in range(39)]
        final = [418, 402, 383, 288]
        other = [416, 402, 379, 288]
        for fixed in (free[:-1] + [[None, None, None, 289]],
                      [final] + free[1:-1] + [other],
                      free[:-2] + [[416, 402, 379, 360], final],
                      free[:-3] + [other, other, final]):
            self.assertEqual(partch_progression(count=39, fixed=fixed), [])

    def test_rewrite_keeps_events_and_versions(self):
        original: list[list[int | None]] = [[418, 402, 383, 288], [416, 402, 379, 288], [418, 402, 383, 288]]
        rows = partch_progression(count=3, min_root_positions=3, min_steps=2, fixed=original)
        project = partch_project(rows, durations=['1/3', '7/6', '3/2'], bpm=108)
        previous = deepcopy(c.current(project))
        revised = rewrite_partch(project, 1, 2, fixed=[[None, 402, None, None]], min_root_positions=3)
        self.assertEqual(c.current(project), revised)
        self.assertEqual(c.current(project, previous['version_id']), previous)
        self.assertEqual(revised['parent'], previous['version_id'])
        self.assertEqual(c.tempo(revised), 108)
        native = verify_partch(revised)
        self.assertEqual(native['durations'], [[1, 3], [7, 6], [3, 2]])
        self.assertEqual(native['rows'][1]['pitches'][1], 402)
        self.assertNotEqual(native['rows'][1]['pitches'], original[1])
        changed = set(revised['operation']['changed_event_ids'])
        self.assertTrue(changed)
        self.assertLessEqual(changed, {line[1]['id'] for line in previous['score']['voices']})
        for before, after in zip(previous['score']['voices'], revised['score']['voices'], strict=True):
            self.assertEqual(before[0], after[0])
            self.assertEqual(before[2], after[2])
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'rewrite.json'
            c.write_project(project, path)
            restored = c.read_project(path)
            self.assertEqual(verify_partch(c.current(restored)), native)
            self.assertEqual(c.current(restored, previous['version_id']), previous)

    def test_unsatisfiable_rewrite_is_atomic(self):
        rows = partch_progression(count=2, min_root_positions=2, min_steps=0)
        project = partch_project(rows)
        before = deepcopy(project)
        pins = [rows[0]['pitches']]
        for start, end in ((-1, 1), (0, 0), (0, 3), (True, 2)):
            with self.assertRaisesRegex(ValueError, 'window'):
                rewrite_partch(project, start, end)
        with self.assertRaisesRegex(ValueError, 'no solution'):
            rewrite_partch(project, 0, 1, fixed=pins)
        with self.assertRaisesRegex(ValueError, 'no solution'):
            rewrite_partch(project, 0, 1, fixed=[[None, None, None, 289]], require_change=False)
        self.assertEqual(project, before)
        revised = rewrite_partch(project, 0, 1, fixed=pins, require_change=False)
        self.assertEqual(verify_partch(revised)['rows'], rows)
        self.assertEqual(revised['operation']['changed_event_ids'], [])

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

    def test_partch_certificate_inventory_and_scope(self):
        rows = partch_progression(min_steps=7)
        version = c.current(partch_project(rows, durations=['1/3', '7/6'] * 5))
        cert = partch_certificate(version)
        self.assertEqual(cert['status'], 'source_generated')
        self.assertEqual(cert['expected'], list(PARTCH_DECLARATIONS))
        source = cert['source']
        self.assertEqual(acceptance.check_declarations(source, cert['expected']), cert['expected'])
        self.assertEqual(cert['source_sha256'], c.digest(source))
        self.assertEqual(cert['score_sha256'], version['score_sha256'])
        self.assertEqual(cert['spec_sha256'], version['spec_sha256'])
        self.assertIn(c.lean_score_literal(version['score']), source)
        self.assertIn('floating_point_hz', cert['scope']['python_only'])
        self.assertNotIn('hz', source.lower())
        self.assertNotIn('native_decide', source)
        self.assertEqual(source.count('by decide +kernel'), len(PARTCH_DECLARATIONS))
        self.assertEqual(partch_certificate(deepcopy(version)), cert)
        with self.assertRaisesRegex(ValueError, 'coverage mismatch'):
            acceptance.check_declarations(source, cert['expected'][:-1])

    def test_partch_certificate_rejects_rehashed_tampering(self):
        rows = partch_progression(count=2, min_root_positions=2, min_steps=0)
        version = c.current(partch_project(rows))
        for field in ('degree', 'hz', 'pitch', 'duration'):
            with self.subTest(field=field):
                changed = deepcopy(version)
                event = changed['score']['voices'][0][0]
                if field == 'pitch':
                    event['pitch']['alter'] += 1
                elif field == 'duration':
                    event['duration'] = [1, 2]
                else:
                    event['source'][field] += 1
                changed['score_sha256'] = c.digest(changed['score'])
                with self.assertRaisesRegex(ValueError, 'Partch score disagrees'):
                    partch_certificate(changed)

    @unittest.skipUnless(os.environ.get('COMPOSER_LEAN_ROOT'), 'requires built Musiclib')
    def test_partch_certificate_kernel_audit(self):
        fixed = [[418, 402, 383, 288], [416, 402, 379, 288], [418, 402, 383, 288]]
        rows = partch_progression(count=3, min_root_positions=3, min_steps=2, fixed=fixed)
        version = c.current(partch_project(rows, durations=['1/3', '7/6', '3/2']))
        cert = partch_certificate(version)
        source, expected = cert['source'], cert['expected']
        root = Path(os.environ['COMPOSER_LEAN_ROOT'])
        with TemporaryDirectory() as directory:
            axioms = acceptance.audit(source, Path(directory) / 'Partch.lean', root, expected)
            self.assertEqual(set(axioms), {'ComposerProof.' + name for name in expected})
            mutations = {
                'Degree': ('[[418, 416, 418]', '[[419, 416, 418]'),
                'Duration': ('NNRat.divNat 1 3', 'NNRat.divNat 1 2'),
                'Shape': ('⟨0, 2, 416', '⟨0, 1, 416'),
                'Steps': ('map steps = [2, 2, 2]', 'map steps = [1, 2, 2]'),
            }
            score = deepcopy(version['score'])
            score['voices'][0][0]['pitch']['alter'] += 1
            mutations['Projection'] = (c.lean_score_literal(version['score']), c.lean_score_literal(score))
            for label, (before, after) in mutations.items():
                with self.subTest(label=label):
                    self.assertIn(before, source)
                    target = Path(directory) / f'Changed{label}.lean'
                    with self.assertRaisesRegex(ValueError, 'Lean failed'):
                        acceptance.audit(source.replace(before, after, 1), target, root, expected)
                    log = target.with_suffix('.log').read_text(encoding='utf-8')
                    self.assertIn('decide', log)
                    self.assertIn('false', log)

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
                from Services.Composer.acceptance import package_sources
                files = {name: archive.read(name) for name in archive.namelist()}
                sources = package_sources(project, files)
                self.assertEqual(sources['partch_proof'][1], list(PARTCH_DECLARATIONS))
                with self.assertRaisesRegex(ValueError, 'Partch certificate'):
                    package_sources(project, dict(files, **{'partch.lean': b''}))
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
