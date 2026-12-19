"""Run or reconstruct the registered symbolic-study-v2 experiment."""

import argparse
import json
import secrets
import subprocess
import sys
from pathlib import Path

from .baselines import markov_adapter
from .benchmark import (BenchmarkError, digest, load_frozen_test_executor, replay_test_audit,
                        validate_corpus)
from .cli import _read, _write
from .study_corpus import COUNTS, SEEDS, hidden_tasks, preflight, public_tasks, registration
from .study_training import public_study


def _bank_record(bank, held):
    return {'bank_hash': digest(bank), 'profile_hash': digest(registration()),
            'test_task_hashes': {task['task_id']: digest(task) for task in held}}


def _prepare(private):
    private.mkdir(mode=0o700)
    bank = {'bank_seed': secrets.randbits(128), 'ids': [secrets.token_hex(16) for _ in range(COUNTS['test'])]}
    held = hidden_tasks(**bank)
    preflight(public_tasks() + held, 'test')
    _write(private / 'bank.json', bank)
    _write(private / 'inputs.json', held)
    record = _bank_record(bank, held)
    _write(private / 'bank-manifest.json', record)
    return {'n': len(held), 'bank_commitment': digest(record)}


def _validate_inputs(public, private):
    bank = _read(private / 'bank.json')
    held = _read(private / 'inputs.json')
    if len(bank['ids']) != COUNTS['test'] or digest(held) != digest(hidden_tasks(**bank)):
        raise BenchmarkError('hidden inputs changed')
    record = _bank_record(bank, held)
    if _read(private / 'bank-manifest.json') != record:
        raise BenchmarkError('preflight bank changed')
    tasks = public_tasks()
    train = {task['task_id']: task for task in tasks if task['split'] == 'train'}
    for seed in SEEDS:
        for item in _read(public / str(seed) / 'feedback.json'):
            if item['added']:
                tasks.append(dict(train[item['task_id']], task_id=item['candidate_id'], target=item['output']['score']))
    validate_corpus(tasks + held)
    return record


def _audit(private, manifest, model):
    audit_path = private / 'audit' / 'hidden-test-1.json'
    ledger_path = private / 'ledger.json'
    replay = replay_test_audit(audit_path, private / 'inputs.json', ledger_path=ledger_path)
    ledger, audit = _read(ledger_path), _read(audit_path)
    if (not replay['matches'] or audit['manifest'] != manifest or audit['adapter'] != model.metadata()
            or len(ledger['submissions']) != 1 or replay['summary']['submission'] != 1
            or ledger['schema'] != 'musiclib.benchmark.test-ledger' or ledger['version'] != 1):
        raise BenchmarkError('hidden audit differs from frozen submission')
    submission = ledger['submissions'][0]
    if (any(submission[key] != manifest[key] for key in ('configuration_hash', 'model_hash'))
            or Path(submission['audit_file']).name != audit_path.name):
        raise BenchmarkError('ledger differs from selected checkpoint')
    for record in audit['records']:
        attempts = record['attempts']
        if (attempts[-1]['status'] == 'adapter_error'
                or any(a['attempt'] != i or a['elapsed_seconds'] < 0 for i, a in enumerate(attempts, 1))
                or any(a['elapsed_seconds'] > b['elapsed_seconds'] for a, b in zip(attempts, attempts[1:]))
                or (attempts[-1]['status'] == 'returned'
                    and digest(model.generate(record['request'])) != record['response_hash'])):
            raise BenchmarkError('hidden response differs from selected checkpoint')
    return replay['summary']


def _private(root, action, binding):
    public, private = root / 'public', root / 'private'
    if action == 'prepare':
        return _prepare(private)
    selection = _read(public / 'selection.json')
    if digest(selection) != binding['selection_hash'] or selection['submission_seed'] != SEEDS[0]:
        raise BenchmarkError('frozen selection changed')
    bank_record = _validate_inputs(public, private)
    if digest(bank_record) != binding['bank_commitment']:
        raise BenchmarkError('private bank differs from pre-training commitment')
    if selection['profile_hash'] != bank_record['profile_hash']:
        raise BenchmarkError('study configuration changed after preflight')
    profile = registration()
    config = {key: profile[key] for key in ('profile_id', 'decoding', 'budgets')} | {'seed': SEEDS[0]}
    selected = selection['selected']
    if selected not in ('initial', 'updated'):
        raise BenchmarkError('invalid checkpoint')
    model = markov_adapter(public / str(SEEDS[0]) / f'{selected}.json', config)
    if model.metadata() != selection['bindings'][str(SEEDS[0])]['models'][selected]:
        raise BenchmarkError('selected checkpoint changed')
    manifest = {'model_hash': model.metadata()['model_hash'], 'configuration_hash': digest(config),
                'configuration': config, 'selection_hash': binding['selection_hash'],
                'bank_commitment': binding['bank_commitment'], 'submission_limit': 1, **bank_record}
    frozen = private / 'frozen-test-manifest.json'
    if action == 'submit' and not frozen.exists():
        with frozen.open('x', encoding='utf-8') as stream:
            json.dump(manifest, stream)
    if digest(_read(frozen)) != digest(manifest):
        raise BenchmarkError('frozen experiment changed')
    if action == 'submit':
        executor = load_frozen_test_executor(private / 'inputs.json', adapter=model, frozen_manifest=manifest,
                                             ledger_path=private / 'ledger.json', audit_root=private / 'audit')
        return executor.run()
    return _audit(private, manifest, model)


def _worker(root, action, binding):
    process = subprocess.run([sys.executable, '-B', '-m', 'Services.Benchmark.study', '_worker', str(root)],
                             input=json.dumps([action, binding]), text=True, capture_output=True)
    if process.returncode:
        raise BenchmarkError(f'private study {action} failed')
    result = json.loads(process.stdout)
    fields = {'n', 'bank_commitment'} if action == 'prepare' else {'submission', 'n', 'successes', 'success_rate'}
    if set(result) != fields or result['n'] != COUNTS['test']:
        raise BenchmarkError('invalid private summary')
    return result


def run(root, *, replay):
    if replay:
        commitment = _read(root / 'summary.json')['bank_commitment']
    else:
        root.mkdir(parents=True, exist_ok=False)
        commitment = _worker(root, 'prepare', None)['bank_commitment']
    selection = public_study(root / 'public', replay=replay)
    binding = {'selection_hash': digest(selection), 'bank_commitment': commitment}
    if not replay:
        test = _worker(root, 'submit', binding)
        _write(root / 'summary.json', {**binding, 'test': test})
    verified = _worker(root, 'audit', binding)
    if _read(root / 'summary.json') != {**binding, 'test': verified}:
        raise BenchmarkError('held-out summary changed')
    return {'selected': selection['selected'], 'submission_seed': SEEDS[0], 'successes': selection['successes'],
            'runs_per_checkpoint': selection['runs_per_checkpoint'], 'interval': selection['interval'], 'test': verified}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['run', 'replay', 'public', 'replay-public', '_worker'])
    parser.add_argument('root', type=Path)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.action == '_worker':
        try:
            result = _private(root, *json.load(sys.stdin))
        except Exception:
            parser.exit(1, 'private study failed\n')
    elif args.action in ('public', 'replay-public'):
        selection = public_study(root, replay=args.action == 'replay-public')
        result = {key: selection[key] for key in ('selected', 'successes', 'interval', 'runs_per_checkpoint')}
    else:
        result = run(root, replay=args.action == 'replay')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
