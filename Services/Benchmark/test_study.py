import unittest
from collections import Counter
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

from Services.Benchmark.benchmark import BenchmarkError, digest, validate_corpus
from Services.Benchmark.cli import _read, _write
from Services.Benchmark.study import _bank_record, _private, _validate_inputs, _worker, run
from Services.Benchmark.study_corpus import (COUNTS, SEEDS, _text_hash, hidden_tasks, preflight,
                                             public_tasks, registration)
from Services.Benchmark.study_training import public_study
from Services.Composer.composer import build_score


@contextmanager
def altered(path, change):
    original = path.read_bytes()
    data = _read(path)
    change(data)
    try:
        _write(path, data)
        yield
    finally:
        path.write_bytes(original)


class StudyCorpusRegression(unittest.TestCase):
    def test_source_hash_normalizes_line_endings(self):
        with TemporaryDirectory() as directory:
            path = Path(directory) / 'checker.py'
            path.write_bytes(b'first\nsecond\n')
            expected = _text_hash(path)
            path.write_bytes(b'first\r\nsecond\r\n')
            self.assertEqual(_text_hash(path), expected)
            path.write_bytes(b'first\r\nchanged\r\n')
            self.assertNotEqual(_text_hash(path), expected)

    def test_registration_covers_checker_sources(self):
        sources = registration()['runtime']['source_sha256']
        services = Path(__file__).resolve().parents[1]
        for name in ('Benchmark/benchmark.py', 'Composer/generator_check.py',
                     'Composer/generator_plan.py', 'Composer/generator_proof.py'):
            with self.subTest(source=name):
                self.assertEqual(sources[name], _text_hash(services / name))

    def test_cross_split_duplicates_for_diagnostic_seeds(self):
        public = public_tasks()
        ids = [str(i) for i in range(COUNTS['test'])]
        for seed in range(100, 160):
            with self.subTest(seed=seed):
                result = validate_corpus(public + hidden_tasks(seed, ids))
                self.assertEqual(result['tasks'], sum(COUNTS.values()))
                self.assertEqual(result['near_duplicate_pairs'], [])

    def test_seed_123_bar_boundary_windows(self):
        public = public_tasks()
        held = hidden_tasks(123, [str(i) for i in range(18)])
        self.assertEqual(validate_corpus(public + held)['near_duplicate_pairs'], [])
        for task in public:
            self.assertNotIn([3, 1], task['input']['durations'])
        for task in held:
            rhythm = task['input']['durations']
            self.assertEqual(len(rhythm), 8)
            for start in range(5):
                self.assertIn([3, 1], rhythm[start:start + 4])
        preflight(public + held, 'test')


class StudyIntegration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name) / 'study'
        cls.public = cls.root / 'public'
        cls.private = cls.root / 'private'
        cls.first = cls.public / str(SEEDS[0])
        cls.summary = run(cls.root, replay=False)
        cls.selection = _read(cls.public / 'selection.json')
        cls.binding = {'selection_hash': digest(cls.selection),
                       'bank_commitment': digest(_read(cls.private / 'bank-manifest.json'))}

    def test_registered_groups_and_feedback(self):
        self.assertEqual(run(self.root, replay=True), self.summary)
        self.assertEqual(self.selection['interval']['n'], COUNTS['dev'])
        self.assertEqual(self.selection['interval']['groups'], 12)
        self.assertEqual(self.selection['runs_per_checkpoint'], COUNTS['dev'] * len(SEEDS))
        self.assertEqual(self.selection['submission_seed'], SEEDS[0])
        self.assertEqual(len(self.selection['strata']), 9)
        scores = self.selection['successes']
        self.assertEqual(self.summary['selected'], 'updated' if scores['updated'] > scores['initial'] else 'initial')
        samples = _read(self.public / 'initial-sequences.json')
        self.assertEqual(len(samples), COUNTS['train'])
        for seed in SEEDS:
            folder = self.public / str(seed)
            feedback = _read(folder / 'feedback.json')
            updated = _read(folder / 'updated-sequences.json')
            self.assertEqual(updated[:len(samples)], samples)
            self.assertEqual(len(feedback), len(samples))
            self.assertGreater(len(updated), len(samples))
            self.assertEqual(len({tuple(row['pitches']) for row in updated}), len(updated))
            self.assertEqual([item['candidate_id'] for item in feedback if item['added']],
                             [item['candidate_id'] for item in updated[len(samples):]])
            self.assertTrue(all(item['feedback']['reward'] == 1 for item in feedback if item['added']))

    def test_held_out_material_and_single_submission(self):
        bank = _read(self.private / 'bank.json')
        private_values = [str(bank['bank_seed']), *bank['ids']]
        for path in [self.root / 'summary.json', *self.public.rglob('*.json')]:
            text = path.read_text(encoding='utf-8')
            self.assertFalse(any(value in text for value in private_values))
        held = _read(self.private / 'inputs.json')
        self.assertEqual(len(held), COUNTS['test'])
        self.assertTrue(all('target' not in task for task in held))
        self.assertEqual(set(Counter(t['source_group'] for t in held).values()), {3})
        with self.assertRaises(BenchmarkError):
            _worker(self.root, 'submit', self.binding)
        self.assertEqual(len(_read(self.private / 'ledger.json')['submissions']), 1)
        with self.assertRaises(FileExistsError):
            run(self.root, replay=False)

    def test_report_changed_checker_version(self):
        def change_checker(profile):
            profile['runtime']['source_sha256'].pop('Composer/generator_proof.py')

        with altered(self.public / 'registration.json', change_checker):
            with self.assertRaisesRegex(BenchmarkError, 'version mismatch.*Composer/generator_proof'):
                public_study(self.public, replay=True)

    def test_reject_changed_training_or_dev(self):
        cases = [('tasks.json', lambda tasks: tasks.pop()),
                 ('registration.json', lambda profile: profile['seeds'].pop()),
                 (f'{SEEDS[0]}/initial.json', lambda model: model['starts'].clear()),
                 (f'{SEEDS[0]}/updated.json', lambda model: model['transitions'].clear()),
                 (f'{SEEDS[0]}/feedback.json', lambda rows: rows[0]['feedback'].update(reward=-1)),
                 (f'{SEEDS[0]}/updated-sequences.json', lambda rows: rows.pop()),
                 (f'{SEEDS[0]}/dev-report.json', lambda report: report['results'].pop()),
                 (f'{SEEDS[0]}/dev-report.json', lambda report: report['results'][0]['systems']['updated']['score'].update(reward=-1))]
        for filename, change in cases:
            with self.subTest(filename=filename), altered(self.public / filename, change):
                with self.assertRaises(BenchmarkError):
                    public_study(self.public, replay=True)
        missing = self.first.with_name('removed-seed')
        self.first.rename(missing)
        try:
            with self.assertRaises(FileNotFoundError):
                public_study(self.public, replay=True)
        finally:
            missing.rename(self.first)

    def test_reject_replaced_bank_even_when_inputs_regenerated(self):
        path = self.private / 'bank.json'
        with altered(path, lambda bank: bank.update(bank_seed=bank['bank_seed'] + 1)):
            replacement = hidden_tasks(**_read(path))
            with altered(self.private / 'inputs.json', lambda tasks: tasks.__setitem__(slice(None), replacement)):
                with self.assertRaisesRegex(BenchmarkError, 'preflight bank changed'):
                    _validate_inputs(self.public, self.private)
                record = _bank_record(_read(path), replacement)
                with altered(self.private / 'bank-manifest.json', lambda data: data.update(record)):
                    for action in ('submit', 'audit'):
                        with self.subTest(action=action), self.assertRaisesRegex(BenchmarkError, 'pre-training commitment'):
                            _private(self.root, action, self.binding)

    def test_private_audit_rejects_transposed_feedback(self):
        held = _read(self.private / 'inputs.json')
        prefix = next(t['input']['score'] for t in held if t['task_type'] == 'continuation')
        for event in prefix['voices'][0]:
            event['pitch']['octave'] += 1

        with TemporaryDirectory(dir=self.private) as temp:
            for seed in SEEDS:
                relative = Path(str(seed)) / 'feedback.json'
                rows = _read(self.public / relative)
                if seed == SEEDS[0]:
                    accepted = next(item for item in rows if item['added'])
                    accepted['output']['score'] = prefix
                _write(Path(temp) / relative, rows)
            with self.assertRaisesRegex(BenchmarkError, 'duplicates'):
                _validate_inputs(Path(temp), self.private)

    def test_private_audit_binding(self):
        for filename, change in [('ledger.json', lambda data: data['submissions'][0].update(model_hash='other')),
                                 ('inputs.json', lambda tasks: tasks.pop()),
                                 ('frozen-test-manifest.json', lambda data: data.update(submission_limit=2)),
                                 ('audit/hidden-test-1.json', lambda data: data['records'].pop())]:
            with self.subTest(filename=filename), altered(self.private / filename, change):
                with self.assertRaises(BenchmarkError):
                    _worker(self.root, 'audit', self.binding)
        for key in self.binding:
            with self.subTest(key=key), self.assertRaises(BenchmarkError):
                _worker(self.root, 'audit', {**self.binding, key: 'changed'})

    def test_transposed_training_subsequence_in_prefix(self):
        tasks = public_tasks()
        prefix = next(task for task in tasks if task['task_type'] == 'continuation')
        prefix['input']['score'] = build_score([[76, 77, 79, 77]])
        with self.assertRaisesRegex(BenchmarkError, 'duplicates'):
            validate_corpus(tasks)
