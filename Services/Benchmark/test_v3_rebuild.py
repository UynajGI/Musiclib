import json
import os
import tempfile
import unittest
from collections import Counter
from pathlib import Path

from Services.Benchmark.benchmark import digest
from Services.Benchmark.v3.bank_plan import AXES, FORMS, registration
from Services.Benchmark.v3.pilot import read
from Services.Benchmark.v3.rebuild import checked, evidence, historical, run
from Services.Benchmark.v3.structure import meter_duration
from Services.Benchmark.v3.structure_scan import sample
from Services.Benchmark.v3.structure_dcml import infer_measures


class BankPlanTest(unittest.TestCase):
    def test_core_design(self):
        plan = registration()
        self.assertEqual(plan['status'], 'draft')
        self.assertIsNone(plan['approval'])
        self.assertEqual(len(plan['core']), 25)
        self.assertEqual(len({digest(c) for c in plan['core']}), 25)
        for axis, values in AXES.items():
            self.assertEqual({c[axis] for c in plan['core']}, set(values))
        for cell in plan['requirements'].values():
            self.assertIn(cell['axes'], plan['core'])
            for form in FORMS:
                self.assertEqual(cell['difficulty'][form], dict(standard=10, advanced=10))
        self.assertEqual(plan['minimum']['per_form'], 500)
        self.assertEqual(plan['minimum']['per_form_all_scales'], 1200)

    def test_adjacent_boundaries_and_meter(self):
        self.assertEqual(meter_duration('(6)/(8)'), 3)
        self.assertIsNone(meter_duration('(3)9/8'))
        notes = [dict(mc=i, measure=str(i), quarterbeats=str(4*i-3), beat_offset='1',
                      source=dict(line=i, raw=dict(timesig='4/4'))) for i in range(1, 4)]
        bars = infer_measures(notes)
        self.assertEqual(list(bars), [1, 2])
        self.assertEqual(bars[1]['duration_qb'], '4')
        self.assertFalse(infer_measures(notes + [dict(notes[1], quarterbeats='6')]))

    def test_tampered_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'index.json'
            path.write_bytes(b'{}')
            self.assertEqual(checked(path, digest({})), b'{}')
            path.write_bytes(b'{ }')
            with self.assertRaisesRegex(ValueError, 'changed input'):
                checked(path, digest({}))


@unittest.skipUnless(os.environ.get('MUSICLIB_P0_ROOT'), 'requires frozen seven-bank and cohort330')
class HistoricalTest(unittest.TestCase):
    def test_ledger_replay_and_permissions(self):
        root = Path(os.environ['MUSICLIB_P0_ROOT'])
        openscore = root/'openscore.2YidjvJ6'
        args = (openscore/'seven-bank', root/'ten-gates-7ido03k6/seven-permissions-v2.json',
                root/'regression-bd89faf/cohort330/records.json')
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp)/'first'
            result = run(*args, root, openscore/'frozen', output)
            self.assertEqual(result, run(*args, root, openscore/'frozen', Path(tmp)/'second'))
            for name, sha in read(output/'index.json')['files'].items():
                checked(output/name, sha)
            data = read(output/'summary.json')
            self.assertEqual((data['files'], data['works'], data['eligible_new']), (2289, 1043, 0))
            self.assertEqual(data['permissions'], {'historical_only': 1041, 'missing': 2})
            self.assertEqual(data['collections']['lieder']['aliases'], 48)
            with (output/'inventory.jsonl').open(encoding='utf-8') as ledger:
                groups = [json.loads(row) for row in ledger]
            selected = sample(groups, 100)
            self.assertEqual(selected, sample(groups[::-1], 100))
            self.assertEqual(len({g['work'] for g in selected}), 100)
            self.assertEqual(len({g['collection'] for g in selected}), 7)
            with (output/'exposure.jsonl').open(encoding='utf-8') as ledger:
                records = [json.loads(row) for row in ledger]
            self.assertFalse(any(r['eligible_new'] for r in records))
            self.assertEqual(Counter(r['split'] for r in records),
                             {'train': 3990, 'reference': 60, 'target': 60, 'ood': 1041, None: 2})
        archive, rights, _ = historical(*args)
        source = next(r for r in archive['sources'] if r['collection'] == 'mozart')
        entry = next(e for e in archive['inventory'] if e['work'] == source['work'])
        proof = rights['permissions'][source['id']]
        proof['training']['allowed'] = True
        proof['training']['sha256'] = digest({k: v for k, v in proof['training'].items() if k != 'sha256'})
        with self.assertRaisesRegex(ValueError, 'inconsistent permissions'):
            evidence(entry, source, proof, rights['local_readme_sha256']['mozart'])
