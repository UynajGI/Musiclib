"""Reproducible symbolic pilot, with the held-out run in a separate process."""

import argparse
import json
import random
import secrets
import subprocess
import sys
import time
from pathlib import Path

from Services.Composer.composer import build_score
from Services.Composer.generator_plan import Plan
from .audit_reference import fixtures
from .baselines import composer_candidate, markov_adapter, violating_candidate
from .benchmark import (Benchmark, BenchmarkError, CommandAdapter, add_composer_rule, audit_candidate,
                        batch_reward, digest, load_frozen_test_executor, make_task, replay_test_audit,
                        score_distribution, validate_corpus)
from .cli import _read, _write, main
from .reporting import sounded_voices


PROFILE = Path(__file__).with_name('profile.json')


def example(name, split, kind, domain, plan, harmony, rules, seed, parent=None, durations=None):
    input_score, locked, window = None, [], None
    if parent is not None:
        input_score = build_score([parent])
        if kind == 'local_edit':
            window = {'start': len(parent) - 1, 'end': len(parent)}
            locked = [e['id'] for e in input_score['voices'][0][:-1]]
    task = make_task(name, kind, plan, source_group='synthetic/' + name, split=split, rules=rules,
                     harmony=harmony, domain=domain, seed=seed, input_score=input_score,
                     locked_event_ids=locked, writable_window=window, training_allowed=split == 'train',
                     source_uri='urn:musiclib:pilot:v1:' + name)
    if durations:
        task['input']['durations'] = durations
    task['rights']['content_sha256'] = digest(task['input'])
    return task


def melody(length, bounds, rhythm=None):
    plan = Plan(key='C major', meter=(length, 4), sections=[('A', 1)], parts={'lead': bounds}).harmony(['I'])
    return plan.rhythm('lead', [rhythm or [1] * length])


def pentatonic(plan):
    return add_composer_rule(plan, 'pentatonic', 'pitch', 'lead', allowed=[0, 2, 4, 7, 9], modulo_octave=True)


def prepare(root):
    western, modal, rhythm = _read(PROFILE)['domains']
    train, candidates, sequences = [], [], []
    for i, (notes, domain, pattern) in enumerate([
            ([60, 64, 67, 72], western, [1, 1, 1, 1]), ([67, 69, 72, 74, 72], modal, [1] * 5),
            ([55, 62, 59], rhythm, [2, 1, 2]), ([60, 62, 63, 65, 67, 69], western, [1] * 6),
            ([64, 62, 60, 57, 55, 60, 64], modal, [1] * 7), ([72, 70, 67, 62], rhythm, [1, 2, 1, 2])]):
        plan = melody(sum(pattern), (min(notes), max(notes)), pattern)
        if domain == modal:
            plan = pentatonic(plan)
        task = example(f'train-{i}', 'train', 'constrained_generation', domain, plan, ['I'],
                       ['range', 'pentatonic'] if domain == modal else ['range'], i,
                       durations=[[n, 1] for n in pattern])
        score = build_score([[{'pitch': p, 'duration': [d, 1]} for p, d in zip(notes, pattern)]])
        task['rights']['content_sha256'] = digest(score)
        good = {'score': score}
        bad = violating_candidate(task, good)
        train.append(task)
        candidates.append({'task_id': task['task_id'], 'candidate': good,
                           'preference_pairs': [{'left': good, 'right': bad}]})
        sequences.append({'task_id': task['task_id'], 'pitches': notes})
    dev = []
    for i, (rule, plan, harmony, _, _) in enumerate(fixtures()):
        if rule == 'range':
            continue
        if rule in ('steps', 'pentatonic'):
            plan = plan.rhythm('lead', [(1, 1, 1)])
        if rule == 'space':
            plan = plan.rhythm('hi', [(1, 1)]).rhythm('lo', [(1, 1)])
        dev.append(example('dev-' + rule, 'dev', 'constrained_generation', modal if rule == 'pentatonic' else western,
                           plan, harmony, ['range', rule], i + 10))
    dev.extend([
        example('dev-continue', 'dev', 'continuation', modal, pentatonic(melody(6, (60, 79))), ['I'],
                ['range', 'pentatonic'], 17, [60, 67, 64]),
        example('dev-edit', 'dev', 'local_edit', western, melody(5, (57, 75)), ['I'], ['range'], 18,
                [60, 61, 65, 64, 80]),
        example('dev-cycle', 'dev', 'constrained_generation', rhythm, melody(7, (54, 72), [2, 2, 3]),
                ['I'], ['range'], 19, durations=[[2, 1], [2, 1], [3, 1]])])
    private = root / 'private'
    private.mkdir(mode=0o700)
    seed = secrets.randbits(64)
    rng = random.Random(seed)
    cycle = rng.sample([3, 3, 2], 3)
    prefix = [rng.randrange(51, 55), rng.randrange(65, 70), rng.randrange(55, 60), rng.randrange(60, 65)]
    parent = rng.sample([60, 62, 64, 67, 69, 72, 74, 76], 5) + [61]
    held = [example('held-' + secrets.token_hex(16), 'test', kind, domain, plan, ['I'], rules, i, notes, durations)
            for i, (kind, domain, plan, rules, notes, durations) in enumerate([
                ('constrained_generation', rhythm, melody(8, (50, 68), cycle), ['range'], None, [[n, 1] for n in cycle]),
                ('continuation', western, melody(7, (48, 74)), ['range'], prefix, None),
                ('local_edit', modal, pentatonic(melody(6, (60, 76))), ['range', 'pentatonic'], parent, None)])]
    validate_corpus(train + dev + held)
    for task in dev + held:
        witness = composer_candidate(task)
        result = audit_candidate(dict(task, split='dev'), witness)
        if not result.reward:
            raise BenchmarkError(('infeasible pilot task', task['task_type'], task['rules'], result.status,
                                  [v['kind'] for v in result.counterexamples[:3]]))
    _write(private / 'inputs.json', held)
    _write(root / 'tasks.json', train + dev)
    _write(root / 'candidates.json', candidates)
    _write(root / 'sequences.json', sequences)
    return train + dev, candidates, sequences


def adapter_check(root, corpus, task, checkpoint, config):
    local = markov_adapter(checkpoint, config)
    external = CommandAdapter([sys.executable, '-B', '-m', 'Services.Benchmark.pilot', 'generate', str(root)],
                              name='markov-command', model_version='1', model_hash=local.metadata()['model_hash'],
                              configuration=config, timeout_seconds=config['budgets']['max_seconds_per_task'])
    runs = [corpus.run(task['task_id'], adapter, output_dir=root / f'adapter-{index}', budget=config['budgets'])
            for index, adapter in enumerate((local, external, local))]
    if (any(row['attempts'][-1]['status'] != 'returned' for row in runs)
            or len({digest([r['request'], r['response'], r['score']]) for r in runs}) != 1):
        raise BenchmarkError('adapter or repeat mismatch')
    return runs[0]['response_hash']


def sensitivity(train):
    plan = add_composer_rule(melody(4, (60, 79)), 'steps', 'melodic', 'lead', allowed=[-2, -1, 0, 1, 2])
    task = example('sensitivity', 'dev', 'constrained_generation', 'western_tonal', plan, ['I'], ['steps'], 0)
    reference = [[60, 62, 64, 65], [67, 68, 70, 72]]
    rows = {}
    for name, notes in [('permuted', [[60, 65, 62, 64], [67, 72, 68, 70]]),
                        ('repeated', [[60, 60, 60, 60], [72, 72, 72, 72]])]:
        rows[name] = {'sequences': notes, 'statistics': score_distribution(notes, reference, train),
                      'rewards': [audit_candidate(task, build_score([x])).reward for x in notes]}
    if (any(rows['permuted']['rewards']) or not all(rows['repeated']['rewards'])
            or rows['permuted']['statistics']['muspy_pitch_range_mean_gap'] != 0
            or rows['repeated']['statistics']['muspy_pitch_range_mean_gap'] <= 0):
        raise BenchmarkError('sensitivity contrast failed')
    return {'reference': reference, 'cases': rows}


def run(root):
    root.mkdir(parents=True, exist_ok=False)
    tasks, candidates, sequences = prepare(root)
    output = root / 'reports'
    private = root / 'private'
    profile = _read(PROFILE)
    counts = {key: sum(task['split'] == key for task in tasks) for key in ('train', 'dev')}
    counts['test'] = len(_read(private / 'inputs.json'))
    if counts != profile['pilot_counts']:
        raise BenchmarkError('pilot denominators differ from registered counts')
    main(['full-acceptance', '--tasks', str(root / 'tasks.json'), '--test-inputs', str(private / 'inputs.json'),
          '--profile', str(PROFILE), '--train-sequences', str(root / 'sequences.json'),
          '--candidates', str(root / 'candidates.json'), '--out-dir', str(output)])
    corpus = Benchmark(tasks, profile)
    batch = [{'task_id': item['task_id'], 'candidate_id': side, 'output': item['preference_pairs'][0][side]}
             for item in candidates for side in ('left', 'right')]
    started = time.perf_counter()
    rewards = batch_reward(corpus, batch)
    elapsed = time.perf_counter() - started
    _write(output / 'batch-metrics.json', {'n': len(batch), 'seconds': elapsed,
           'candidates_per_second': len(batch) / elapsed, 'checker': 'Composer.verify_plan',
           'rules_hash': digest(_read(PROFILE.with_name('rules.json')))})
    if (len(rewards) != len(batch) or len(_read(output / 'preferences.json')) != len(candidates)
            or any(row['reward'] != (item['candidate_id'] == 'left') or row['evidence'] !=
                   corpus.score(item['task_id'], item['output']).to_dict() for item, row in zip(batch, rewards))):
        raise BenchmarkError('batch reward or preferences mismatch')
    _write(output / 'batch.json', rewards)
    run_info = _read(output / 'summary.json')
    dev = _read(output / 'dev-report.json')
    config = dev['results'][0]['systems'][dev['selected']]['adapter']['configuration']
    _write(output / 'configuration.json', config)
    response_hash = adapter_check(root, corpus, tasks[-3], run_info['selected_checkpoint'], config)
    training = [x['pitches'] for x in sequences]
    _write(output / 'sensitivity.json', sensitivity(training))
    stats = {}
    for system in dev['summary']:
        pieces = []
        for row in dev['results']:
            record = row['systems'][system]
            if system == 'random_filtered':
                if record['selected'] is None:
                    continue
                record = record['attempts'][record['selected']]
            if record['score']['parseable']:
                pieces.append(sounded_voices(record['response']['score'])[0])
        stats[system] = score_distribution(pieces, training, training)
    _write(output / 'distributions.json', stats)
    n = sum(task['split'] == 'dev' for task in tasks)
    if dev['summary']['negative']['successes'] or dev['summary']['composer']['successes'] != n:
        raise BenchmarkError('baseline calibration failed')
    submission = subprocess.run([sys.executable, '-B', '-m', 'Services.Benchmark.pilot', 'submit', str(root)],
                                 check=True, capture_output=True, text=True)
    summary = json.loads(submission.stdout)
    replay = replay_test_audit(private / 'audit' / 'hidden-test-1.json', private / 'inputs.json',
                               ledger_path=private / 'ledger.json')
    if not replay['matches'] or replay['summary'] != summary:
        raise BenchmarkError('hidden replay mismatch')
    _write(output / 'summary.json', {**run_info, 'test_status': 'completed', 'test': summary})
    for task in _read(private / 'inputs.json'):
        if any(task['task_id'] in p.read_text(encoding='utf-8') for p in output.iterdir() if p.is_file()):
            raise BenchmarkError('hidden ID found in ordinary reports')
    result = {'test': summary, 'selected': dev['selected'], 'dev': {k: v['successes'] for k, v in dev['summary'].items()},
              'dev_n': n, 'batch': len(batch), 'adapter_hash': response_hash, 'replay': True}
    _write(output / 'pilot.json', result)
    print(json.dumps(result))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['run', 'generate', 'submit'])
    parser.add_argument('root', type=Path)
    args = parser.parse_args()
    path = args.root.resolve()
    if args.action == 'run':
        run(path)
    else:
        report = path / 'reports'
        model = markov_adapter(_read(report / 'summary.json')['selected_checkpoint'], _read(report / 'configuration.json'))
        if args.action == 'generate':
            print(json.dumps(model.generate(json.load(sys.stdin))))
        else:
            hidden = path / 'private'
            executor = load_frozen_test_executor(hidden / 'inputs.json', adapter=model,
                frozen_manifest=_read(hidden / 'frozen-test-manifest.json'), ledger_path=hidden / 'ledger.json',
                audit_root=hidden / 'audit')
            print(json.dumps(executor.run()))
