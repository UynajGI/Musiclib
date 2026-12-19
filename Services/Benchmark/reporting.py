from collections import Counter, defaultdict
from statistics import mean, median, variance

from Services.Composer.composer import _midi_pitch
from .benchmark import BenchmarkError, audit_candidate, digest, evaluate_pair


def sounded_voices(score):
    return [[_midi_pitch(event['pitch']) for event in voice if event['pitch'] is not None]
            for voice in score['voices']]


def authorized_sequences(rows, sft):
    sources = {(item['task_id'], tuple(notes)) for item in sft for notes in sounded_voices(item['target'])}
    if not isinstance(rows, list) or len(rows) < 2:
        raise BenchmarkError('provide at least two training sequences')
    sequences = []
    for row in rows:
        if (not isinstance(row, dict) or set(row) != {'task_id', 'pitches'} or not isinstance(row['pitches'], list)
                or (row.get('task_id'), tuple(row['pitches'])) not in sources):
            raise BenchmarkError('each training sequence must match an authorized accepted voice')
        sequences.append(row['pitches'])
    return sequences


def paired_records(initial, updated, groups):
    def index(records):
        by_id = {row['task_id']: row for row in records}
        if not records or len(by_id) != len(records):
            raise BenchmarkError('checkpoint records require distinct task IDs')
        return by_id

    left, right = index(initial), index(updated)
    if not isinstance(groups, dict) or left.keys() != right.keys() or left.keys() != groups.keys():
        raise BenchmarkError('checkpoints and group mapping must cover the same task IDs')
    for key, row in left.items():
        a, b = row.get('adapter'), right[key].get('adapter')
        if (not a or not b or a.get('configuration') != b.get('configuration')
                or a.get('timeout_seconds') != b.get('timeout_seconds')
                or any(meta.get('configuration_hash') != digest(meta['configuration']) for meta in (a, b))):
            raise BenchmarkError('checkpoint inference configurations differ')
        if any(run['score'].get('status') == 'adapter_error' for run in (row, right[key])):
            raise BenchmarkError('cannot compare incomplete runs')
        if (row['request'] != right[key]['request'] or row['request']['task_id'] != key
                or not row['request']['budget'] or row['task_hash'] != right[key]['task_hash']):
            raise BenchmarkError('checkpoint tasks or budgets differ')
    return {'verification': 'unverified_reported_rewards',
            **evaluate_pair([left[k]['score']['reward'] for k in left],
                            [right[k]['score']['reward'] for k in left], groups=[groups[k] for k in left])}


def system_summary(rows, name, profile):
    runs = [row['systems'][name] for row in rows]
    scores = [run['score'] for run in runs]
    rewards = [score['reward'] for score in scores]
    selected = [run['attempts'][-1] if 'attempts' in run else run for run in runs]
    latency = [sum(a['elapsed_seconds'] for a in run.get('attempts', [run])) for run in runs]
    rules = defaultdict(Counter)
    strata = {}
    for row, score, run in zip(rows, scores, selected):
        checked = {item['rule_id']: item for item in score['rule_results']}
        for key in run['request']['rules']:
            counts = rules[key]
            rule = checked.get(key)
            if rule is None:
                counts['missing'] += 1
                continue
            status = rule['layer'] if not rule['applicable'] else 'passed' if rule['valid'] else 'failed'
            counts[status] += 1
            counts['instances'] += rule['coverage']
            counts['violations'] += len(rule['violations'])
        for key in ('domain', 'task_type', 'source_group'):
            group = strata.setdefault(key, {}).setdefault(row[key], {'n': 0, 'successes': 0})
            group['n'] += 1
            group['successes'] += int(score['reward'])
    valid = [s for s in scores if s['parseable']]
    voices = [run['response']['score']['voices'] for run in selected if run['score']['parseable']
              and isinstance(run['response'], dict) and 'score' in run['response']]
    unique = {digest([[(e['pitch'], e['duration']) for e in voice] for voice in piece]) for piece in voices}
    interval = evaluate_pair([0] * len(rows), rewards, seed=profile['interval']['seed'],
                             repetitions=profile['interval']['resamples'], groups=[r['source_group'] for r in rows])
    n = len(rows)
    return {'n': n, 'successes': int(sum(rewards)), 'failures': n - int(sum(rewards)),
            'success_rate': mean(rewards), 'ci95': interval['ci95'], 'median': median(rewards),
            'variance': variance(rewards) if n > 1 else None, 'parseable': len(valid),
            'complete': sum(s['complete'] for s in scores), 'status': dict(Counter(s['status'] for s in scores)),
            'rules': dict(rules), 'strata': strata, 'unique_scores': len(unique),
            'mean_seconds': mean(latency), 'median_seconds': median(latency),
            'attempts': sum(len(r.get('attempts', [r])) for r in runs),
            'track': 'filtered' if name == 'random_filtered' else 'single'}


def replay_dev(report, tasks):
    from .benchmark import task_request
    assigned = [t for t in tasks if t['split'] == 'dev']
    dev = {t['task_id']: t for t in assigned}
    if len(dev) != len(assigned):
        raise BenchmarkError('repeated dev task ID')
    rows, profile = report['results'], report['profile']
    if not dev or len(rows) != len(dev) or set(dev) != {r['task_id'] for r in rows}:
        raise BenchmarkError('dev denominator changed')
    adapters = {name: rows[0]['systems'][name]['adapter'] for name in ('initial', 'updated')}
    config = adapters['initial']['configuration']
    if config != {'seed': config['seed'], 'profile_id': profile['profile_id'], 'decoding': profile['decoding'],
                  'budgets': profile['budgets']} or any(
            meta['configuration'] != config or meta['configuration_hash'] != digest(config) for meta in adapters.values()):
        raise BenchmarkError('checkpoint configuration differs from the profile')
    for row in rows:
        task = dev[row['task_id']]
        if any(row['systems'][key]['adapter'] != meta for key, meta in adapters.items()):
            raise BenchmarkError('checkpoint metadata changed between tasks')
        if digest(task) != row['task_hash'] or any(task[k] != row[k] for k in ('domain', 'task_type', 'source_group')):
            raise BenchmarkError('dev task changed')
        expected = task_request(task, profile['budgets'])
        systems = row['systems']
        if set(systems) != {'initial', 'updated', 'composer', 'random', 'negative', 'random_filtered'}:
            raise BenchmarkError('missing dev system')
        filtered = systems['random_filtered']
        attempts = filtered['attempts']
        if (not 1 <= len(attempts) <= profile['random_filter_limit'] or attempts[0] != systems['random']
                or (not filtered['score']['reward'] and len(attempts) != profile['random_filter_limit'])
                or any(a['score']['reward'] for a in attempts[:-1]) or attempts[-1]['score'] != filtered['score']
                or filtered['selected'] != (len(attempts) - 1 if filtered['score']['reward'] else None)):
            raise BenchmarkError('random selection history changed')
        for run in [r for name, r in systems.items() if name != 'random_filtered'] + attempts[1:]:
            if run['request'] != expected or digest(run['response']) != run['response_hash']:
                raise BenchmarkError('dev request or response changed')
            response = run['response']
            score = audit_candidate(task, response if isinstance(response, dict) else None).to_dict()
            from .benchmark import _generation_failure
            calls = run['calls']
            if (not 1 <= len(calls) <= expected['budget']['max_retries'] + 1
                    or calls[-1]['response_hash'] != run['response_hash']
                    or calls[-1]['elapsed_seconds'] != run['elapsed_seconds']
                    or any(call['status'] != 'adapter_error' for call in calls[:-1])
                    or calls[-1]['status'] not in ('returned', 'timeout', 'adapter_error')
                    or any(call['attempt'] != i or call['elapsed_seconds'] < 0 for i, call in enumerate(calls, 1))
                    or any(a['elapsed_seconds'] > b['elapsed_seconds'] for a, b in zip(calls, calls[1:]))):
                raise BenchmarkError('generation history changed')
            score.update(_generation_failure(run['response'], calls, expected['budget']) or {})
            if digest(score) != digest(run['score']):
                raise BenchmarkError('dev score changed')
    summary = {name: system_summary(rows, name, profile) for name in rows[0]['systems']}
    chosen = 'updated' if summary['updated']['successes'] > summary['initial']['successes'] else 'initial'
    if summary != report['summary'] or chosen != report['selected']:
        raise BenchmarkError('dev summary or selected checkpoint changed')
    return {'matches': True, 'n': len(rows), 'selected': chosen}
