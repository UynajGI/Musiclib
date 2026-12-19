"""Public training, selection and reconstruction for symbolic-study-v2."""

from .baselines import markov_adapter, random_domain_candidate, violating_candidate
from .benchmark import (Benchmark, BenchmarkError, SymbolicMarkovModel, batch_reward, digest, evaluate_pair,
                        make_sft, task_request, training_manifest, validate_corpus)
from .cli import _dev_rows, _read, _write
from .reporting import authorized_sequences, replay_dev, sounded_voices, system_summary
from .study_corpus import SEEDS, preflight, public_tasks, registration


def _archive(path, expected, replay):
    if not replay:
        _write(path, expected)
    if digest(_read(path)) != digest(expected):
        raise BenchmarkError(f'study archive differs: {path.name}')


def _supervision(train):
    accepted = [row for task in train for row in make_sft(task, [{'score': task['target']}])]
    if len(accepted) != len(train):
        raise BenchmarkError('registered supervision did not pass')
    samples = [{'task_id': row['task_id'], 'pitches': sounded_voices(row['target'])[0]} for row in accepted]
    authorized_sequences(samples, accepted)
    return samples


def _fit(path, samples, config, replay):
    model = SymbolicMarkovModel(config['seed']).fit([row['pitches'] for row in samples])
    if not replay:
        model.save(path)
    if path.read_text(encoding='utf-8') != model.serialize():
        raise BenchmarkError('retrained weights differ from checkpoint')
    return markov_adapter(path, config)


def _feedback(corpus, train, initial, samples, seed):
    batch = [{'task_id': task['task_id'], 'candidate_id': f"{seed}/{task['task_id']}",
              'output': initial.generate(task_request(task, corpus.profile['budgets']))} for task in train]
    rewards = batch_reward(corpus, batch)
    seen = {tuple(row['pitches']) for row in samples}
    additions, evidence, targets = [], [], []
    for item, score in zip(batch, rewards, strict=True):
        if (not score['update_allowed'] or score['reward'] not in (0, 1) or not score['parseable']
                or not score['complete'] or score['evidence']['coverage']['uncheckable']):
            raise BenchmarkError('unusable training feedback')
        notes = sounded_voices(item['output']['score'])[0]
        added = score['reward'] == 1 and tuple(notes) not in seen
        evidence.append({**item, 'feedback': score, 'added': added})
        if not added:
            continue
        seen.add(tuple(notes))
        additions.append({'task_id': item['task_id'], 'candidate_id': item['candidate_id'], 'pitches': notes})
        targets.append(dict(corpus.by_id[item['task_id']], task_id=item['candidate_id'], target=item['output']['score']))
    if not additions:
        raise BenchmarkError('feedback produced no new accepted training sequences')
    validate_corpus(corpus.tasks + targets)
    return evidence, additions


def _run_dev(path, dev, systems, profile, seed):
    rows = [_dev_rows(task, systems, profile, seed + task['seed']) for task in dev]
    if any(call['status'] == 'adapter_error' for row in rows for system in row['systems'].values()
           for run in system.get('attempts', [system]) for call in run['calls']):
        _write(path.with_name('dev-incomplete.json'), rows)
        raise BenchmarkError('adapter failure during study')
    summary = {name: system_summary(rows, name, profile) for name in rows[0]['systems']}
    selected = 'updated' if summary['updated']['successes'] > summary['initial']['successes'] else 'initial'
    _write(path, {'profile': profile, 'results': rows, 'summary': summary, 'selected': selected})


def _verify_dev(report, dev, systems, profile, seed):
    if digest(report['profile']) != digest(profile):
        raise BenchmarkError('study profile changed')
    replay_dev(report, dev)
    for task, row in zip(dev, report['results'], strict=True):
        records = row['systems']
        if task['task_id'] != row['task_id'] or any(
                call['status'] == 'adapter_error' for system in records.values()
                for run in system.get('attempts', [system]) for call in run['calls']):
            raise BenchmarkError('incomplete or reordered study results')
        for name, adapter in systems.items():
            run = records[name]
            if run['adapter'] != adapter.metadata() or (run['calls'][-1]['status'] == 'returned'
                    and digest(adapter.generate(run['request'])) != run['response_hash']):
                raise BenchmarkError('dev output differs from reconstructed model')
        for offset, run in enumerate(records['random_filtered']['attempts']):
            draw = seed + task['seed'] + offset
            if run['adapter'] != {'seed': draw} or (run['calls'][-1]['status'] == 'returned'
                    and digest(random_domain_candidate(task, seed=draw)) != run['response_hash']):
                raise BenchmarkError('random baseline changed')
        composer, negative = records['composer'], records['negative']
        if not composer['score']['reward'] or negative['score']['reward'] or digest(
                violating_candidate(task, composer['response'])) != negative['response_hash']:
            raise BenchmarkError('control baseline failed calibration')


def _paired(reports, profile):
    if tuple(reports) != SEEDS:
        raise BenchmarkError('incomplete study seeds')
    pairs, strata = [], {}
    for rows in zip(*(report['results'] for report in reports.values()), strict=True):
        task = rows[0]
        if any(row['task_hash'] != task['task_hash'] for row in rows):
            raise BenchmarkError('unpaired study tasks')
        counts = {name: sum(int(row['systems'][name]['score']['reward']) for row in rows)
                  for name in ('initial', 'updated')}
        delta = (counts['updated'] - counts['initial']) / len(SEEDS)
        pairs.append({'task_id': task['task_id'], 'source_group': task['source_group'],
                      'seed_mean_difference': delta, **counts})
        cell = task['domain'] + '/' + task['task_type']
        totals = strata.setdefault(cell, {'tasks': 0, 'runs_per_checkpoint': 0, 'initial': 0, 'updated': 0})
        totals['tasks'] += 1
        totals['runs_per_checkpoint'] += len(rows)
        for name, count in counts.items():
            totals[name] += count
    interval = profile['interval']
    comparison = evaluate_pair([0] * len(pairs), [p['seed_mean_difference'] for p in pairs],
                               groups=[p['source_group'] for p in pairs], seed=interval['seed'],
                               repetitions=interval['resamples'])
    successes = {name: sum(p[name] for p in pairs) for name in ('initial', 'updated')}
    selected = 'updated' if successes['updated'] > successes['initial'] else 'initial'
    return {'seeds': list(reports), 'runs_per_checkpoint': len(pairs) * len(SEEDS), 'successes': successes,
            'selected': selected, 'submission_seed': SEEDS[0], 'paired': pairs, 'interval': comparison,
            'strata': strata, 'gained': [p['task_id'] for p in pairs if p['seed_mean_difference'] > 0],
            'lost': [p['task_id'] for p in pairs if p['seed_mean_difference'] < 0]}


def public_study(root, *, replay):
    if not replay:
        root.mkdir(parents=True, exist_ok=False)
    profile = registration()
    if replay:
        saved = _read(root / 'registration.json').get('runtime', {})
        current = profile['runtime']
        if saved != current:
            before, after = saved.get('source_sha256', {}), current['source_sha256']
            changes = [key for key in sorted(before.keys() | after.keys()) if before.get(key) != after.get(key)]
            changes.extend(key for key in current if key != 'source_sha256' and saved.get(key) != current[key])
            raise BenchmarkError('study runtime version mismatch: ' + ', '.join(changes or ['registration.json']))
    _archive(root / 'registration.json', profile, replay)
    _archive(root / 'tasks.json', public_tasks(), replay)
    tasks = _read(root / 'tasks.json')
    train, dev = ([task for task in tasks if task['split'] == split] for split in ('train', 'dev'))
    corpus = Benchmark(tasks, profile)
    _archive(root / 'training-manifest.json', training_manifest(tasks), replay)
    if not replay:
        preflight(tasks, 'train')
        preflight(tasks, 'dev')
    samples = _supervision(train)
    _archive(root / 'initial-sequences.json', samples, replay)
    reports, bindings = {}, {}
    for seed in SEEDS:
        folder = root / str(seed)
        if not replay:
            folder.mkdir()
        config = {key: profile[key] for key in ('profile_id', 'decoding', 'budgets')} | {'seed': seed}
        initial = _fit(folder / 'initial.json', samples, config, replay)
        feedback, added = _feedback(corpus, train, initial, samples, seed)
        _archive(folder / 'feedback.json', feedback, replay)
        _archive(folder / 'updated-sequences.json', samples + added, replay)
        updated = _fit(folder / 'updated.json', samples + added, config, replay)
        systems = {'initial': initial, 'updated': updated}
        path = folder / 'dev-report.json'
        if not replay:
            _run_dev(path, dev, systems, profile, seed)
        reports[seed] = _read(path)
        _verify_dev(reports[seed], dev, systems, profile, seed)
        bindings[str(seed)] = {'feedback_hash': digest(feedback), 'report_hash': digest(reports[seed]),
                               'added': len(added), 'models': {k: v.metadata() for k, v in systems.items()}}
    result = {**_paired(reports, profile), 'bindings': bindings, 'profile_hash': digest(profile),
              'tasks_hash': digest(tasks)}
    _archive(root / 'selection.json', result, replay)
    return result
