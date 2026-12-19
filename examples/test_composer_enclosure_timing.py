import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from examples.composer_enclosure_peer import random_source_variant
from examples.composer_enclosure_timing import (
    METHODS, SUCCESS, indices, paired, parse, signature, summarize, worker,
)
from contextlib import redirect_stdout
from io import StringIO


class EnclosureTiming(unittest.TestCase):
    def test_native_source_is_unchanged_and_adapted_patch_is_reproducible(self):
        original = 'class NoteChooser { Random random = new Random(); }\n'
        native, native_patch = random_source_variant(original, 'native')
        adapted, adapted_patch = random_source_variant(original, 'adapted')
        self.assertEqual(native, original)
        self.assertIn('no source patch applied', native_patch)
        self.assertEqual(adapted.count('new Random()'), 0)
        self.assertIn('new Random((long) (Math.random() * 0x1.0p48))', adapted)
        self.assertIn('NoteChooser.java.adapted', adapted_patch)
        self.assertNotEqual(native_patch, adapted_patch)

    def test_compare_rejects_different_modes_or_samples_before_generation(self):
        with TemporaryDirectory() as folder:
            reference = Path(folder)
            output = reference / 'repeat'
            inputs = dict(first=0, count=30, random_mode='adapted')
            (reference/'inputs.json').write_text(json.dumps(inputs), encoding='utf-8')
            command = [sys.executable, '-m', 'examples.composer_enclosure_timing', str(reference), str(output),
                       '--java', 'java', '--javac', 'javac', '--classpath', '.', '--cpu', '0', '--compare', folder]
            for options, reason in [([], 'same random mode'),
                                    (['--random-mode', 'adapted', '--count', '1'], 'same sample indices'),
                                    (['--random-mode', 'adapted', '--seed-start', '1'], 'same sample indices')]:
                with self.subTest(options=options):
                    result = subprocess.run(command + options, capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn(reason, result.stderr)
                    self.assertFalse(output.exists())

    def test_out_of_register_timeout_and_not_run_remain_in_denominator(self):
        events = [[57, 120], [None, 120], [52, 60], [46, 60], [47, 60], [48, 60]]
        record = dict(seed=18, context='Dm,C', events=events, model_ns=1, render_ns=2, encode_ns=3, total_ns=6)
        rows = parse(['timed='+json.dumps(record)], 'narrow', 'internal', 'Dm,C', 18, 3, 'timeout')
        self.assertEqual(rows[0]['events'], events)
        self.assertEqual([r['status'] for r in rows], ['register', 'timeout', 'not_run'])
        self.assertEqual([r['seed'] for r in rows], [18, 19, 20])
        batches = [dict(method=m, pattern='internal', context='Dm,C', rows=rows, first=18, count=3,
                        process=dict(returncode=-9, timeout=True, rss_kib=222)) for m in METHODS]
        summary = summarize(batches)['methods']['narrow']
        self.assertEqual(summary['requested'], 3)
        self.assertEqual(summary['resolved'], 0)
        self.assertEqual(summary['rss_kib']['maximum'], 222)
        self.assertEqual(summary['sample_ms']['total']['n'], 1)
        with self.assertRaises(ValueError):
            indices(batches+batches[:1])

    def test_independent_score_verification_and_seed_mismatch(self):
        stream = StringIO()
        with redirect_stdout(stream):
            worker('phrase', 'boundary', 'C,Dm', 7, 2)
        lines = stream.getvalue().splitlines()
        rows = parse(lines, 'phrase', 'boundary', 'C,Dm', 7, 2, None)
        self.assertEqual([r['status'] for r in rows], ['down', 'up'])
        stale = json.loads(lines[0][6:])
        stale['score']['voices'][1][0]['pitch']['alter'] += 1
        bad = parse(['timed='+json.dumps(stale), lines[0]], 'phrase', 'boundary', 'C,Dm', 7, 2, None)
        self.assertEqual([r['status'] for r in bad], ['invalid', 'invalid'])
        self.assertNotEqual(signature({'phrase': {7: rows[0]}}), signature({'phrase': {7: bad[0]}}))
        self.assertEqual(signature({'phrase': {7: rows[0]}}),
                         signature({'phrase': {7: dict(rows[0], total_ns=0)}}))

    def test_paired_seed_blocks_and_missing_pairs(self):
        a = {('internal', c, i): dict(status='up') for c in ('C,C', 'C,Dm') for i in range(6)}
        b = {k: dict(status='single' if k[1] == 'C,C' else 'up') for k in a}
        result = paired(a, b, SUCCESS['enclosed'])
        self.assertEqual(result, dict(pairs=12, seeds=6, ci95=[0.5, 0.5], difference=0.5))
        b.popitem()
        with self.assertRaises(ValueError):
            paired(a, b, SUCCESS['enclosed'])
