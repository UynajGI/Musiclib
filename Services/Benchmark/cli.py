"""Musiclib Benchmark command line."""

import argparse
import json
import sys
from pathlib import Path

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from Services.Benchmark import composer_candidate, markov_adapter, random_domain_candidate, violating_candidate
from Services.Benchmark.reporting import authorized_sequences, paired_records, replay_dev, system_summary
from Services.Benchmark.benchmark import (Benchmark, BenchmarkError, SymbolicMarkovModel,
    _test_inputs, audit_candidate, digest, evaluate_pair, make_preferences, make_sft,
    replay_test_audit, score_distribution, training_manifest, validate_corpus)


def _read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def _write(path, value):
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


def _training_input(args, path):
    tasks = _read(args.tasks)
    if any(task['split'] == 'test' for task in tasks):
        raise BenchmarkError('training input must exclude test')
    training_manifest(tasks)
    by_id = {task['task_id']: task for task in tasks}
    sft = [row for item in _read(args.candidates)
           for row in make_sft(by_id[item['task_id']], [item['candidate']])]
    dev = [task for task in tasks if task['split'] == 'dev']
    for row in sft:
        validate_corpus([dict(by_id[row['task_id']], target=row['target']), *dev])
    return authorized_sequences(_read(path), sft)


def _comparison(rows, profile):
    before, after = ([row['systems'][key]['score']['reward'] for row in rows] for key in ('initial', 'updated'))
    interval = profile['interval']
    result = evaluate_pair(before, after, seed=interval['seed'], repetitions=interval['resamples'],
                           groups=[row['source_group'] for row in rows])
    for key, direction in [('gained', 1), ('lost', -1)]:
        result[key] = [row['task_id'] for row, a, b in zip(rows, before, after) if b - a == direction]
    return result


def _replay_archive(path, tasks):
    report = _read(path)
    root = Path(path).parent
    replay = replay_dev(report, tasks)
    rows = report['results']
    if _comparison(rows, report['profile']) != _read(root / 'checkpoint-comparison.json'):
        raise BenchmarkError('checkpoint comparison changed')
    sequences = _read(root / 'updated-sequences.json')
    if digest(sequences) != _read(root / 'training-data.json')['sequence_hash']:
        raise BenchmarkError('training sequence archive changed')
    for index, name in enumerate(('initial', 'updated')):
        samples = _read(root / (name + '-sequences.json'))
        if index == 0 and samples != sequences[:len(sequences) // 2]:
            raise BenchmarkError('initial training sequence archive changed')
        expected = digest([item['pitches'] for item in samples])
        checkpoint = root / (name + '.json')
        if expected != report['checkpoint_training_hashes'][index] or expected != _read(checkpoint)['training_hash']:
            raise BenchmarkError('checkpoint training hash changed')
        adapter = markov_adapter(checkpoint, rows[0]['systems'][name]['adapter']['configuration'])
        for row in rows:
            run = row['systems'][name]
            if run['adapter'] != adapter.metadata():
                raise BenchmarkError('checkpoint adapter differs from archived weights')
            if run['score']['status'] == 'adapter_error':
                raise BenchmarkError('incomplete checkpoint run')
            if run['calls'][-1]['status'] == 'returned' and digest(adapter.generate(run['request'])) != run['response_hash']:
                raise BenchmarkError('checkpoint output differs from archived response')
    return replay


def _dev_rows(task, systems, profile, seed):
    from Services.Benchmark.benchmark import CallableAdapter, _generate, _generation_failure, task_request
    request = task_request(task, profile['budgets'])
    rows = {}

    def record(name, generate, metadata):
        adapter = CallableAdapter(generate, name=name, model_version='1',
                                  model_hash=digest(metadata), configuration=profile['decoding'])
        response, calls = _generate(adapter, request)
        result = audit_candidate(task, response if isinstance(response, dict) else None).to_dict()
        result.update(_generation_failure(response, calls, request['budget']) or {})
        rows[name] = {'request': request, 'response': response, 'response_hash': digest(response),
                      'score': result, 'calls': calls, 'elapsed_seconds': calls[-1]['elapsed_seconds'],
                      'adapter': metadata}

    for name, adapter in systems.items():
        record(name, adapter.generate, adapter.metadata())
    record('composer', composer_candidate, {'max_solutions': 1})
    record('negative', lambda req: violating_candidate(req, rows['composer']['response']),
           {'source': 'composer', 'mutation': 'out_of_range'})
    record('random', lambda req: random_domain_candidate(req, seed=seed), {'seed': seed})
    attempts = [rows['random']]
    for offset in range(1, profile['random_filter_limit']):
        if attempts[-1]['score']['reward'] == 1:
            break
        record('attempt', lambda req: random_domain_candidate(req, seed=seed + offset), {'seed': seed + offset})
        attempts.append(rows.pop('attempt'))
    rows['random_filtered'] = {'attempts': attempts, 'selected': len(attempts) - 1
                               if attempts[-1]['score']['reward'] else None,
                               'score': attempts[-1]['score']}
    return {'task_id': task['task_id'], 'source_group': task['source_group'], 'domain': task['domain'],
            'task_type': task['task_type'], 'task_hash': digest(task), 'systems': rows}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    check = commands.add_parser('score')
    check.add_argument('task')
    check.add_argument('candidate')
    check.add_argument('--format', choices=['json', 'musicxml', 'midi', 'lilypond'], default='json')
    check.add_argument('--output')
    audit = commands.add_parser('audit-corpus')
    audit.add_argument('tasks')
    export = commands.add_parser('training-manifest')
    export.add_argument('tasks')
    export.add_argument('output')
    train = commands.add_parser('train')
    train.add_argument('sequences')
    train.add_argument('checkpoint')
    run = commands.add_parser('generate')
    run.add_argument('checkpoint')
    run.add_argument('output')
    run.add_argument('--length', type=int, default=16)
    run.add_argument('--start-pitch', type=int, default=60)
    run.add_argument('--seed', type=int, help='override checkpoint seed for standalone sampling')
    compare = commands.add_parser('compare-checkpoints')
    compare.add_argument('initial')
    compare.add_argument('updated')
    compare.add_argument('groups')
    compare.add_argument('--output')
    metrics = commands.add_parser('metrics')
    metrics.add_argument('generated')
    metrics.add_argument('reference')
    metrics.add_argument('--train', required=True, help='training-only sequences used to freeze the embedding protocol')
    metrics.add_argument('--output')
    for subcommand in (train, metrics):
        subcommand.add_argument('--tasks', required=True)
        subcommand.add_argument('--candidates', required=True)
    dev_replay = commands.add_parser('replay-dev')
    dev_replay.add_argument('report')
    dev_replay.add_argument('tasks')
    replay = commands.add_parser('replay-test-audit')
    replay.add_argument('audit')
    replay.add_argument('test_inputs')
    replay.add_argument('--ledger', required=True)
    acceptance = commands.add_parser('acceptance')
    acceptance.add_argument('--tasks', required=True)
    acceptance.add_argument('--profile', required=True)
    acceptance.add_argument('--candidates', required=True)
    acceptance.add_argument('--out', required=True)
    full = commands.add_parser('full-acceptance')
    full.add_argument('--tasks', required=True)
    full.add_argument('--test-inputs', required=True)
    full.add_argument('--profile', required=True)
    full.add_argument('--train-sequences', required=True)
    full.add_argument('--candidates', required=True)
    full.add_argument('--out-dir', required=True)
    full.add_argument('--seed', type=int, default=0)
    args = parser.parse_args(argv)
    try:
        if args.command == 'full-acceptance':
            tasks = _read(args.tasks)
            profile = _read(args.profile)
            candidates = _read(args.candidates)
            if profile['selection_rule'] != 'dev_successes_tie_initial' or profile['decoding']['attempts_per_task'] != 1:
                raise BenchmarkError('unsupported selection rule or attempt count')
            output = Path(args.out_dir)
            output.mkdir(parents=True, exist_ok=True)
            private = Path(args.test_inputs).resolve().parent
            if output.resolve() in (private, *private.parents):
                raise BenchmarkError('store hidden inputs outside the report directory')
            if any(task.get('split') not in ('train', 'dev') for task in tasks):
                raise BenchmarkError('--tasks must contain only train and dev tasks')
            split = {name: [task for task in tasks if task['split'] == name] for name in ('train', 'dev')}
            split['test'] = list(_test_inputs(_read(args.test_inputs)).values())
            if not all(split.values()):
                raise BenchmarkError('full acceptance requires nonempty train, dev and test splits')
            corpus_audit = validate_corpus(tasks + split['test'])
            if set(corpus_audit['domains']) != set(profile['domains']):
                raise BenchmarkError('corpus domains differ from the registered profile')
            manifest = training_manifest(tasks)
            _write(output / 'training-manifest.json', manifest)
            training_rows = []
            for item in candidates:
                task = next((value for value in split['train'] if value['task_id'] == item['task_id']), None)
                if task is None:
                    raise BenchmarkError('SFT candidate references a non-train task')
                training_rows.extend(make_sft(task, [item['candidate']]))
            by_id = {task['task_id']: task for task in split['train']}
            for row in training_rows:
                source = by_id[row['task_id']]
                validate_corpus([dict(source, target=row['target']), *split['dev'], *split['test']])
            with (output / 'sft.jsonl').open('w', encoding='utf-8') as stream:
                for row in training_rows:
                    stream.write(json.dumps(row, ensure_ascii=False) + '\n')
            preference_rows = []
            for item in candidates:
                task = next((value for value in split['train'] if value['task_id'] == item['task_id']), None)
                if task is None:
                    continue
                for pair in item.get('preference_pairs', []):
                    preference = make_preferences(task, pair['left'], pair['right'])
                    if preference is not None:
                        preference_rows.append(preference)
            _write(output / 'preferences.json', preference_rows)
            sequence_rows = _read(args.train_sequences)
            sequences = authorized_sequences(sequence_rows, training_rows)
            _write(output / 'training-data.json', {'schema': 'musiclib.benchmark.training-data', 'version': 1,
                   'manifest_hash': digest(manifest), 'sft_hash': digest(training_rows),
                   'preferences_hash': digest(preference_rows), 'sequence_hash': digest(sequence_rows)})
            midpoint = len(sequences) // 2
            _write(output / 'initial-sequences.json', sequence_rows[:midpoint])
            _write(output / 'updated-sequences.json', sequence_rows)
            initial = SymbolicMarkovModel(args.seed).fit(sequences[:midpoint])
            updated = SymbolicMarkovModel(args.seed).fit(sequences)
            initial_path, updated_path = output / 'initial.json', output / 'updated.json'
            initial.save(initial_path)
            updated.save(updated_path)
            configuration = {'profile_id': profile['profile_id'], 'seed': args.seed,
                             'decoding': profile['decoding'], 'budgets': profile['budgets']}
            systems = {'initial': markov_adapter(initial_path, configuration),
                       'updated': markov_adapter(updated_path, configuration)}
            report_rows = [_dev_rows(task, systems, profile, args.seed + task['seed']) for task in split['dev']]
            if any(run['score']['status'] == 'adapter_error' for row in report_rows
                   for system in row['systems'].values() for run in system.get('attempts', [system])):
                _write(output / 'dev-incomplete.json', {'profile': profile, 'results': report_rows})
                raise BenchmarkError('incomplete dev run due to adapter failure; selection cancelled')
            scores = {name: [row['systems'][name]['score']['reward'] for row in report_rows]
                      for name in report_rows[0]['systems']}
            rates = {name: system_summary(report_rows, name, profile) for name in scores}
            selected = 'updated' if sum(scores['updated']) > sum(scores['initial']) else 'initial'
            _write(output / 'dev-report.json', {'profile': profile, 'corpus': corpus_audit,
                    'checkpoint_training_hashes': [initial.training_hash, updated.training_hash],
                    'results': report_rows, 'summary': rates, 'selected': selected})
            _write(output / 'checkpoint-comparison.json', _comparison(report_rows, profile))
            _write(output / 'dev-replay.json', _replay_archive(output / 'dev-report.json', tasks))
            model_hash = systems[selected].metadata()['model_hash']
            frozen_manifest = {'model_hash': model_hash,
                               'configuration_hash': digest(configuration),
                               'configuration': configuration,
                               'submission_limit': profile['hidden_test']['submission_limit'],
                               'test_task_hashes': {task['task_id']: digest(task)
                                                    for task in split['test']}}
            _write(private / 'frozen-test-manifest.json', frozen_manifest)
            summary = {'schema': 'musiclib.benchmark.full-acceptance', 'version': 1,
                       'corpus': corpus_audit, 'training_manifest': str(output / 'training-manifest.json'),
                       'sft_rows': len(training_rows), 'initial_checkpoint': str(initial_path),
                       'updated_checkpoint': str(updated_path), 'dev_report': str(output / 'dev-report.json'),
                       'selected_checkpoint': str(output / f'{selected}.json'),
                       'test_status': 'test inputs validated and frozen; submission pending'}
            _write(output / 'summary.json', summary)
            print(json.dumps({'summary': str(output / 'summary.json'), 'dev_tasks': len(report_rows),
                              'sft_rows': len(training_rows)}))
        elif args.command == 'score':
            result = audit_candidate(_read(args.task), args.candidate, input_format=args.format).to_dict()
            if args.output:
                _write(args.output, result)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == 'audit-corpus':
            result = validate_corpus(_read(args.tasks))
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == 'replay-test-audit':
            result = replay_test_audit(args.audit, args.test_inputs, ledger_path=args.ledger)
            print(json.dumps(result, ensure_ascii=False, indent=2))
            if not result['matches']:
                parser.exit(1, 'benchmark: audit replay differs from archived scores\n')
        elif args.command == 'training-manifest':
            result = training_manifest(_read(args.tasks))
            _write(args.output, result)
            print(json.dumps({'manifest': args.output, 'task_count': result['task_count']}))
        elif args.command == 'train':
            model = SymbolicMarkovModel().fit(_training_input(args, args.sequences))
            model.save(args.checkpoint)
            print(json.dumps({'checkpoint': args.checkpoint, 'training_hash': model.training_hash,
                              'examples': model.examples}, ensure_ascii=False))
        elif args.command == 'generate':
            model = SymbolicMarkovModel.load(args.checkpoint)
            from Services.Composer.composer import build_score
            if args.seed is not None:
                model.seed = args.seed
            output = {'score': build_score([model.generate(args.length, start_pitch=args.start_pitch)]),
                      'model_training_hash': model.training_hash, 'seed': model.seed}
            _write(args.output, output)
            print(args.output)
        elif args.command == 'compare-checkpoints':
            result = paired_records(_read(args.initial), _read(args.updated), _read(args.groups))
            if args.output:
                _write(args.output, result)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == 'metrics':
            result = score_distribution(_read(args.generated), _read(args.reference), _training_input(args, args.train))
            if args.output:
                _write(args.output, result)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == 'replay-dev':
            print(json.dumps(_replay_archive(args.report, _read(args.tasks))))
        else:
            tasks, profile, candidates = _read(args.tasks), _read(args.profile), _read(args.candidates)
            if any(task.get('split') == 'test' for task in tasks):
                raise BenchmarkError('acceptance CLI exposes per-task reports; hidden test must use FrozenTestExecutor')
            corpus = Benchmark(tasks, profile)
            if (not tasks or len(tasks) != len(candidates)
                    or {item['task_id'] for item in candidates} != set(corpus.by_id)):
                raise BenchmarkError('acceptance requires exactly one response per assigned task')
            rows = []
            for item in candidates:
                row = corpus.score(item['task_id'], item['candidate'], item.get('format', 'json')).to_dict()
                row['candidate_id'] = item.get('candidate_id')
                rows.append(row)
            result = {'schema': 'musiclib.benchmark.acceptance', 'version': 1,
                      'profile': profile, 'corpus': validate_corpus(tasks), 'results': rows}
            _write(args.out, result)
            print(json.dumps({'report': args.out, 'tasks': len(tasks), 'candidates': len(rows)}))
    except (BenchmarkError, OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(2, f'benchmark: {error}\n')


if __name__ == '__main__':
    main()
