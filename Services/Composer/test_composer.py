import copy
import importlib.util
import json
import tempfile
import unittest
import zipfile
from pathlib import Path

import composer


class ComposerIntegrationTests(unittest.TestCase):
    def test_project_roundtrip_generates_two_real_candidates_and_explanation(self):
        project = composer.make_sample("song")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "song.json"
            composer.write_project(project, path)
            loaded = composer.read_project(path)
            candidates = composer.compose(loaded, seed=41, count=2)
            self.assertEqual([c["rank"] for c in candidates], [1, 2])
            self.assertTrue(all(c["verification"]["status"] == "passed" for c in candidates))
            self.assertEqual(composer.explain(composer.current(loaded))["version_id"], "v1")

    def test_text_prepare_keeps_unparsed_intent_without_inventing_constraints(self):
        spec = composer.prepare("写得更安静些，约 32 小节，96 BPM")
        controls = spec["controls"]
        self.assertEqual([item["kind"] for item in controls["hard"]], ["length", "tempo"])
        self.assertEqual(len(controls["unresolved"]), 1)
        self.assertEqual(controls["preferences"], [])

    def test_lock_conflict_identifies_constraint_and_event(self):
        project = composer.make_sample("song")
        score = composer.current(project)["score"]
        eid = score["voices"][0][0]["id"]
        spec = copy.deepcopy(composer.current(project)["spec"])
        spec["controls"]["locked"].append({"id": "lock-first", "target": {"event_id": eid},
                                            "pitch": {"letter": "B", "alter": 0, "octave": 3},
                                            "source": {"kind": "user", "text": "keep this note"}})
        result = composer.verify(score, spec)
        self.assertEqual(result["violations"][0]["constraint_id"], "lock-first")
        self.assertEqual(result["violations"][0]["event_id"], eid)

    def test_rewrite_refuses_changes_outside_declared_events_and_preserves_parent(self):
        project = composer.make_sample("song")
        parent = composer.current(project)
        changed = copy.deepcopy(parent["score"])
        changed["voices"][0][1]["pitch"] = {"letter": "F", "alter": 0, "octave": 4}
        with self.assertRaisesRegex(ValueError, "out-of-scope"):
            composer.rewrite(project, changed, writable=[{"event_id": changed["voices"][0][0]["id"]}])
        self.assertEqual(project["current"], "v1")

    def test_locked_positions_and_partial_windows(self):
        project = composer.make_sample('quartet-32')
        frozen = copy.deepcopy(project)
        for change in ('reorder', 'cross_voice', 'drift', 'partial_window'):
            score = copy.deepcopy(composer.current(project)['score'])
            a, b = score['voices'][:2]
            writable = [dict(event_id=a[40]['id'])]
            if change == 'reorder':
                a[-2:] = reversed(a[-2:])
            elif change == 'cross_voice':
                a[60], b[60] = b[60], a[60]
            elif change == 'drift':
                writable.append(dict(event_id=a[42]['id']))
                a[40]['duration'], a[42]['duration'] = [3, 2], [1, 2]
            else:
                writable = [dict(voice=0, start=[40, 1], end=[81, 2])]
                a[40]['pitch']['octave'] -= 1
            with self.assertRaisesRegex(ValueError, 'out-of-scope'):
                composer.rewrite(project, score, writable=writable)
            self.assertEqual(project, frozen)

    def test_allowed_edit_keeps_parent(self):
        project = composer.make_sample('song')
        parent = copy.deepcopy(composer.current(project))
        score = copy.deepcopy(parent['score'])
        event = score['voices'][0][1]
        event['pitch']['letter'] = 'E'
        version = composer.rewrite(project, score, writable=[dict(event_id=event['id'])])
        self.assertEqual(composer.current(project, version['parent']), parent)
        self.assertEqual(version['score'], score)

    def test_certificate_is_frozen_and_stale_evidence_is_rejected(self):
        project = composer.make_sample("media")
        bundle = composer.certificate_bundle(project)
        self.assertEqual(composer.replay_bundle(bundle, project)["lean_status"], "pending remote Lean execution")
        project["versions"][0]["score"]["voices"][0][0]["pitch"]["letter"] = "B"
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            composer.replay_bundle(bundle, project)

    def test_arbitrary_lean_text_identifier_is_rejected(self):
        self.assertEqual(composer.safe_lean_identifier("safe_name2"), "safe_name2")
        with self.assertRaises(ValueError): composer.safe_lean_identifier("x := by sorry")

    def test_quartet_fixture_has_128_beats_and_four_voice_common_windows(self):
        project = composer.make_sample("quartet-32")
        version = composer.current(project)
        self.assertEqual([len(v) for v in version["score"]["voices"]], [128] * 4)
        report = composer.verify(version["score"], version["spec"], quartet=True)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(len(report["ensemble_check"]["four_voice_windows"]), 128)
        self.assertEqual(version["score"]["voices"][0][0]["pitch"], version["score"]["voices"][0][96]["pitch"])
        self.assertEqual(version["operation"]["kind"], "create")

    @unittest.skipUnless(importlib.util.find_spec("mido"), "mido is required for MIDI encoding check")
    def test_quartet_midi_encodes_625000_microsecond_tempo(self):
        import mido
        project = composer.make_sample("quartet-32")
        data = composer.export_score(composer.current(project)["score"], "midi", bpm=96)
        midi = mido.MidiFile(file=__import__("io").BytesIO(data))
        tempos = [message.tempo for track in midi.tracks for message in track if message.type == "set_tempo"]
        self.assertEqual(tempos, [625000])
        self.assertEqual(midi.ticks_per_beat, 480)
        self.assertEqual(composer._io_module("midi").read(data)["ppqn"], 480)

    def test_quartet_motive_return_failure_is_reported(self):
        project = composer.make_sample("quartet-32")
        version = composer.current(project)
        score = copy.deepcopy(version["score"])
        score["voices"][0][96]["pitch"] = {"letter": "C", "alter": 0, "octave": 5}
        report = composer.verify(score, version["spec"], quartet=True)
        kinds = [violation["kind"] for violation in report["violations"]]
        self.assertIn("motive_return_mismatch", kinds)
        self.assertTrue(report["boundary_events"])

    def test_four_family_samples_are_complete_four_part_short_scores(self):
        for name in ("long-form", "song", "cross-tradition", "media"):
            version = composer.current(composer.make_sample(name))
            self.assertEqual([len(voice) for voice in version["score"]["voices"]], [32] * 4)
            self.assertEqual(composer.verify(version["score"], version["spec"])["status"], "passed")

    def test_ensemble_checks_catch_duration_mismatch(self):
        project = composer.make_sample("quartet-32")
        version = composer.current(project)
        score = copy.deepcopy(version["score"])
        score["voices"][2].pop()
        report = composer.verify(score, version["spec"], quartet=True)
        self.assertEqual(report["status"], "failed")
        self.assertIn("ensemble_duration_mismatch", [v["kind"] for v in report["violations"]])

    def test_conditional_information_requires_real_probability_adapter(self):
        project = composer.make_sample("cross-tradition")
        with self.assertRaisesRegex(RuntimeError, "configure a real model"):
            composer.compose(project, backend_name="probability")

    def test_delivery_package_replays_offline_and_detects_tampering(self):
        project = composer.make_sample("song")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "project.json"
            composer.write_project(project, path)
            cert = json.dumps(composer.certificate_bundle(project)).encode()
            files = {"project.json": path.read_bytes(), "certificate.json": cert,
                     'score-data.json': composer.canonical(json.loads(cert)['score_data']),
                     'score.json': json.dumps(composer.current(project)['score']).encode()}
            manifest = composer.package_manifest(project, files)
            files["manifest.json"] = json.dumps(manifest).encode()
            result = composer.replay_delivery(files)
            self.assertEqual(result["status"], "package-integrity-passed")
            files["score.json"] += b"tamper"
            with self.assertRaisesRegex(ValueError, "hash mismatch"):
                composer.replay_delivery(files)

    def test_acceptance_rejections(self):
        project = composer.make_sample('quartet-32')
        version = composer.current(project)
        for case in ('silent', 'return', 'unknown'):
            score, spec = copy.deepcopy((version['score'], version['spec']))
            if case == 'silent':
                for event in score['voices'][2]:
                    event['pitch'] = None
            if case == 'return':
                score['voices'][0][96]['pitch']['alter'] += 1
            if case == 'unknown':
                spec['controls']['hard'].append(dict(id='unknown', kind='unregistered', source={}))
            self.assertEqual(composer.verify(score, spec)['status'], 'failed', case)
        cert = composer.certificate_bundle(project)
        files = {'project.json': composer.canonical(project), 'score.json': composer.canonical(version['score']),
                 'certificate.json': composer.canonical(cert)}
        for case in ('replace', 'missing', 'empty'):
            data = files.copy()
            if case == 'replace':
                data['score.json'] = b'{}'
            if case == 'missing':
                del data['score.json']
            manifest = composer.package_manifest(project, {} if case == 'empty' else data)
            data['manifest.json'] = composer.canonical(manifest)
            with self.assertRaises(ValueError, msg=case):
                composer.replay_delivery(data)
        cert['score_data']['voices'][0].clear()
        with self.assertRaises(ValueError):
            composer.replay_bundle(cert, project)
        source = composer.generate_lean_certificate(project)
        self.assertIn('\ntheorem quartet', source)
        self.assertNotIn('\\n', source)

    def test_musicxml_and_lilypond_exports_are_actual_serializations(self):
        project = composer.make_sample("song")
        score = composer.current(project)["score"]
        for fmt in ("musicxml", "lilypond"):
            data = composer.export_score(score, fmt)
            self.assertTrue(data)
            decoded = composer.decode_score(data, fmt)
            self.assertEqual(
                [[{k: e[k] for k in ("pitch", "duration")} for e in voice] for voice in decoded["voices"]],
                [[{k: e[k] for k in ("pitch", "duration")} for e in voice] for voice in score["voices"]],
            )
        self.assertEqual(json.loads(json.dumps(score))["voices"][0][0]["pitch"]["letter"], "C")


if __name__ == "__main__":
    unittest.main()
