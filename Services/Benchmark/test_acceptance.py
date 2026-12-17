import json
import tempfile
import unittest
from pathlib import Path

from Services.Benchmark import load_frozen_test_executor, make_task, markov_adapter, replay_test_audit
from Services.Benchmark.cli import main
from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan


class AcceptanceIntegration(unittest.TestCase):
    def test_full_acceptance_trains_selects_and_replays(self):
        plan = Plan(key='C major', meter=(2, 4), sections=[('A', 1)],
                    parts={'lead': (60, 72), 'bass': (48, 60)}).progression([(2, 'I')])
        train = make_task('train-1', 'constrained_generation', plan, source_group='a',
                          split='train', rules=['range'], harmony=['I'], training_allowed=True)
        dev = dict(train, task_id='dev', source_group='b', split='dev', domain='modal_traditional')
        hidden = make_task('hidden', 'constrained_generation', plan, source_group='c',
                           split='test', domain='rhythmic_traditional', rules=['range'], harmony=['I'])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            private = root / 'private'
            private.mkdir()
            output = root / 'reports'
            inputs = private / 'inputs.json'
            inputs.write_text(json.dumps([hidden]), encoding='utf-8')
            (root / 'tasks.json').write_text(json.dumps([train, dev]), encoding='utf-8')
            (root / 'sequences.json').write_text(json.dumps([
                {'task_id': 'train-1', 'pitches': [64, 67]},
                {'task_id': 'train-1', 'pitches': [48, 48]}]), encoding='utf-8')
            (root / 'candidates.json').write_text(json.dumps([
                {'task_id': 'train-1', 'candidate': build_score([[64, 67], [48, 48]])}]), encoding='utf-8')
            main(['full-acceptance', '--tasks', str(root / 'tasks.json'), '--test-inputs', str(inputs),
                  '--profile', str(Path(__file__).with_name('profile.json')),
                  '--train-sequences', str(root / 'sequences.json'), '--candidates', str(root / 'candidates.json'),
                  '--out-dir', str(output)])
            sft = json.loads((output / 'sft.jsonl').read_text(encoding='utf-8'))
            self.assertEqual(sft['task_id'], 'train-1')
            report = json.loads((output / 'dev-report.json').read_text(encoding='utf-8'))
            self.assertEqual(set(report['summary']), {'initial', 'updated', 'composer', 'random', 'negative', 'random_filtered'})
            self.assertTrue(all(row['n'] == 1 for row in report['summary'].values()))
            self.assertEqual(report['summary']['composer']['successes'], 1)
            self.assertEqual(report['summary']['negative']['successes'], 0)
            self.assertIn('range', {v['kind'] for v in report['results'][0]['systems']['negative']['score']['counterexamples']})
            manifest = json.loads((private / 'frozen-test-manifest.json').read_text(encoding='utf-8'))
            adapter = markov_adapter(output / (report['selected'] + '.json'), manifest['configuration'])
            ledger = private / 'ledger.json'
            executor = load_frozen_test_executor(inputs, adapter=adapter, frozen_manifest=manifest,
                                                 ledger_path=ledger, audit_root=private / 'audit')
            summary = executor.run()
            replay = replay_test_audit(private / 'audit' / 'hidden-test-1.json', inputs, ledger_path=ledger)
            self.assertTrue(replay['matches'])
            self.assertEqual(summary, replay['summary'])
            from Services.Benchmark.cli import _replay_archive
            from Services.Benchmark import BenchmarkError
            archive = output / 'dev-report.json'
            self.assertTrue(_replay_archive(archive, [train, dev])['matches'])
            for file, field, value in [('updated.json', 'seed', 99), ('checkpoint-comparison.json', 'n', 9),
                                       ('training-data.json', 'sequence_hash', 'changed')]:
                path = output / file
                original = path.read_text(encoding='utf-8')
                path.write_text(json.dumps({**json.loads(original), field: value}), encoding='utf-8')
                with self.assertRaises(BenchmarkError):
                    _replay_archive(archive, [train, dev])
                path.write_text(original, encoding='utf-8')
            report['results'][0]['systems']['updated']['adapter']['model_hash'] = '0' * 64
            archive.write_text(json.dumps(report), encoding='utf-8')
            with self.assertRaises(BenchmarkError):
                _replay_archive(archive, [train, dev])
