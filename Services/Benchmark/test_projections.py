import json
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark.audit_reference import fixtures
from Services.Benchmark.benchmark import _fingerprint, _load_score, audit_candidate, make_task
from Services.Benchmark.pilot import example, melody
from Services.Composer.composer import build_score, score_without_ids
from Services.IO import score_io


class ProjectionIntegration(unittest.TestCase):
    def setUp(self):
        self.tasks = {key: make_task(key, 'constrained_generation', plan, source_group=key,
                                     split='dev', rules=[key], harmony=harmony)
                      for key, plan, harmony, _, _ in fixtures()}

    def test_catalog_boundaries_and_localization(self):
        catalog = json.loads(Path(__file__).with_name('rules.json').read_text(encoding='utf-8'))
        self.assertEqual({item['id'] for item in catalog['entries']}, set(self.tasks))
        for key, _, _, good, bad in fixtures():
            with self.subTest(rule=key):
                result = audit_candidate(self.tasks[key], build_score(good))
                self.assertEqual(result.reward, 1)
                self.assertGreater(result.rule_results[0]['coverage'], 0)
                changed = build_score(bad)
                failed = audit_candidate(self.tasks[key], {'score': changed, 'certificate': result.certificate})
                self.assertEqual(failed.reward, 0)
                self.assertNotEqual(result.certificate['source_sha256'], failed.certificate['source_sha256'])
                self.assertTrue(failed.rule_results[0]['violations'])
                del changed['voices'][0][0]['duration']
                self.assertFalse(audit_candidate(self.tasks[key], changed).parseable)

    def test_transposition_time_scaling_and_part_permutation(self):
        for shift in (0, 1, 8):
            notes = build_score([[60 + shift, 62 + shift, 64 + shift]])
            self.assertEqual(audit_candidate(self.tasks['steps'], notes).reward, 1)
            self.assertEqual(audit_candidate(self.tasks['pentatonic'], notes).reward, int(shift == 0))
        scaled = build_score([[{'pitch': p, 'duration': [2, 1]} for p in (60, 62, 64)]])
        result = audit_candidate(self.tasks['steps'], scaled)
        self.assertTrue(result.rule_results[0]['valid'])
        self.assertFalse(result.complete)
        swapped = audit_candidate(self.tasks['space'], build_score([[48, 48], [60, 67]]))
        self.assertFalse(swapped.rule_results[0]['valid'])

    def test_additive_rhythm_preserves_total_but_rejects_wrong_onsets(self):
        task = example('cycle', 'dev', 'constrained_generation', 'rhythmic_traditional',
                       melody(7, (54, 72), [2, 2, 3]), ['I'], ['range'], 0)
        result = audit_candidate(task, build_score([[60] * 7]))
        self.assertEqual(result.reward, 0)
        self.assertIn('rhythm', {v['kind'] for v in result.counterexamples})

    def test_round_trip_event_order_spelling_rests_and_multi_voice(self):
        score = build_score([[None, 61, 62, None], [48, None, 55, 50]])
        score['voices'][0][1]['pitch'] = {'letter': 'D', 'alter': -1, 'octave': 4}
        with tempfile.TemporaryDirectory() as tmp:
            for fmt in ('musicxml', 'midi', 'lilypond'):
                with self.subTest(fmt=fmt):
                    path = Path(tmp) / ('duet.' + fmt)
                    path.write_bytes(score_io.FORMATS[fmt].write(score_without_ids(score)))
                    restored, projection = _load_score(path, fmt)
                    self.assertEqual(_fingerprint(restored), _fingerprint(score))
                    if fmt == 'midi':
                        self.assertIn('pitch_spelling', projection['lost_fields'])
                    else:
                        self.assertEqual(score_without_ids(restored), score_without_ids(score))

    def test_midi_cannot_certify_strict_resolution(self):
        good = list(fixtures())[-1][3]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'satb.mid'
            path.write_bytes(score_io.FORMATS['midi'].write(build_score(good)))
            result = audit_candidate(self.tasks['resolution'], path, input_format='midi')
            self.assertEqual(result.reward, 0)
            self.assertEqual(result.rule_results[0]['layer'], 'uncheckable')
            from Services.Benchmark import Benchmark, batch_reward
            task = dict(self.tasks['resolution'], split='train')
            task['rights'] = dict(task['rights'], training_allowed=True)
            corpus = Benchmark([task], {})
            rows = batch_reward(corpus, [{'task_id': 'resolution', 'output': path, 'format': 'midi'},
                                         {'task_id': 'resolution', 'output': {'version': 1, 'voices': []}}])
            self.assertIsNone(rows[0]['reward'])
            self.assertFalse(rows[0]['update_allowed'])
            self.assertTrue(rows[1]['update_allowed'])
            self.assertEqual(rows[1]['reward'], 0)
