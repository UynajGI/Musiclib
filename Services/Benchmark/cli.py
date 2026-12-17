"""Musiclib Benchmark command line."""

import argparse
import json
import hashlib
from pathlib import Path

from benchmark import (Benchmark, BenchmarkError, SymbolicMarkovModel,
                       _test_inputs, audit_candidate,
                       evaluate_pair, replay_test_audit, score_distribution,
                       training_manifest, validate_corpus)


def _read(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


def _write(path, value):
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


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
    run.add_argument('--seed', type=int, default=0)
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
    full.add_argument('--updated-candidates', required=True)
    full.add_argument('--out-dir', required=True)
    full.add_argument('--seed', type=int, default=0)
    args = parser.parse_args(argv)
    try:
        if args.command == 'full-acceptance':
            tasks = _read(args.tasks)
            profile = _read(args.profile)
            candidates = _read(args.candidates)
            updated_candidates = _read(args.updated_candidates)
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
            manifest = training_manifest(tasks + split['test'])
            _write(output / 'training-manifest.json', manifest)
            training_rows = []
            for item in candidates:
                task = next((value for value in split['train'] if value['task_id'] == item['task_id']), None)
                if task is None:
                    raise BenchmarkError('SFT candidate references a non-train task')
                training_rows.extend(__import__('benchmark').make_sft(task, [item['candidate']]))
            _write(output / 'sft.jsonl', '\n'.join(json.dumps(row, ensure_ascii=False) for row in training_rows) + '\n')
            preference_rows = []
            for item in candidates:
                task = next((value for value in split['train'] if value['task_id'] == item['task_id']), None)
                if task is None:
                    continue
                for pair in item.get('preference_pairs', []):
                    preference = __import__('benchmark').make_preferences(task, pair['left'], pair['right'])
                    if preference is not None:
                        preference_rows.append(preference)
            _write(output / 'preferences.json', preference_rows)
            _write(output / 'initial-sequences.json', _read(args.train_sequences))
            sequences = _read(args.train_sequences)
            if len(sequences) < 2:
                raise BenchmarkError('real checkpoint training needs at least two train sequences')
            initial = SymbolicMarkovModel(args.seed).fit(sequences[:max(1, len(sequences)//2)])
            updated = SymbolicMarkovModel(args.seed + 1).fit(sequences)
            initial_path, updated_path = output / 'initial.json', output / 'updated.json'
            initial.save(initial_path)
            updated.save(updated_path)
            report_rows = []
            by_id = {task['task_id']: task for task in split['dev']}
            for item in updated_candidates:
                if item['task_id'] not in by_id:
                    raise BenchmarkError('updated candidate references a non-dev task')
                report_rows.append(audit_candidate(by_id[item['task_id']], item['candidate'],
                                                   input_format=item.get('format', 'json')).to_dict())
            _write(output / 'dev-report.json', {'profile': profile, 'corpus': corpus_audit,
                                                 'checkpoint_training_hashes': [initial.training_hash, updated.training_hash],
                                                 'results': report_rows})
            initial_scores = []
            updated_scores = []
            for task in split['dev']:
                initial_item = next((x for x in candidates if x.get('task_id') == task['task_id']), None)
                updated_item = next((x for x in updated_candidates if x.get('task_id') == task['task_id']), None)
                initial_scores.append(float(audit_candidate(task, initial_item['candidate'],
                                                            input_format=initial_item.get('format', 'json')).reward) if initial_item else 0.0)
                updated_scores.append(float(audit_candidate(task, updated_item['candidate'],
                                                            input_format=updated_item.get('format', 'json')).reward) if updated_item else 0.0)
            group_names = [task['source_group'] for task in split['dev']]
            _write(output / 'checkpoint-comparison.json', evaluate_pair(initial_scores, updated_scores,
                    seed=args.seed, repetitions=int(profile['interval']['resamples']), groups=group_names))
            model_hash = hashlib.sha256(updated_path.read_bytes()).hexdigest()
            configuration = {'profile_id': profile['profile_id'], 'seed': args.seed,
                             'decoding': profile['decoding'], 'budgets': profile['budgets']}
            frozen_manifest = {'model_hash': model_hash,
                               'configuration_hash': __import__('benchmark').digest(configuration),
                               'configuration': configuration,
                               'submission_limit': profile['hidden_test']['submission_limit'],
                               'test_task_hashes': {task['task_id']: __import__('benchmark').digest(task)
                                                    for task in split['test']}}
            _write(private / 'frozen-test-manifest.json', frozen_manifest)
            summary = {'schema': 'musiclib.benchmark.full-acceptance', 'version': 1,
                       'corpus': corpus_audit, 'training_manifest': str(output / 'training-manifest.json'),
                       'sft_rows': len(training_rows), 'initial_checkpoint': str(initial_path),
                       'updated_checkpoint': str(updated_path), 'dev_report': str(output / 'dev-report.json'),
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
            model = SymbolicMarkovModel().fit(_read(args.sequences))
            model.save(args.checkpoint)
            print(json.dumps({'checkpoint': args.checkpoint, 'training_hash': model.training_hash,
                              'examples': model.examples}, ensure_ascii=False))
        elif args.command == 'generate':
            model = SymbolicMarkovModel.load(args.checkpoint)
            output = {'score': {'version': 1, 'voices': [[{'pitch': _spelling(p), 'duration': [1, 1], 'id': f'gen-{i}'}
                                                            for i, p in enumerate(model.generate(args.length, start_pitch=args.start_pitch))]]},
                      'model_training_hash': model.training_hash}
            _write(args.output, output)
            print(args.output)
        elif args.command == 'compare-checkpoints':
            result = evaluate_pair(_read(args.initial), _read(args.updated), groups=_read(args.groups))
            if args.output:
                _write(args.output, result)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        elif args.command == 'metrics':
            result = score_distribution(_read(args.generated), _read(args.reference), _read(args.train))
            if args.output:
                _write(args.output, result)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            tasks, profile, candidates = _read(args.tasks), _read(args.profile), _read(args.candidates)
            if any(task.get('split') == 'test' for task in tasks):
                raise BenchmarkError('acceptance CLI exposes per-task reports; hidden test must use FrozenTestExecutor')
            corpus = Benchmark(tasks, profile)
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


def _spelling(midi):
    pc = midi % 12
    names = [('C',0),('C',1),('D',0),('E',-1),('E',0),('F',0),('F',1),('G',0),('A',-1),('A',0),('B',-1),('B',0)]
    letter, alter = names[pc]
    return {'letter': letter, 'alter': alter, 'octave': midi // 12 - 1}


if __name__ == '__main__':
    main()
