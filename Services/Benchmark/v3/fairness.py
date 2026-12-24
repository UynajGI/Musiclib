from collections import Counter

from ..benchmark import digest, task_request
from .bank import score_response
from .native_io import verify as verify_native_io, verify_response
from .registry import REGISTRY
from .report import dimension


USAGE = ('elapsed_ns', 'cpu_ns', 'tokens', 'cost')
TOOLS = {'sampling': [], 'feedback_repair': ['diagnostics'], 'tool_assisted': ['hard_rule_filter']}


def call_binding(model, task_id, track, index, call):
    payload = {k:v for k,v in call.items() if k != 'binding'}
    return digest(dict(model=digest(model), id=task_id, track=track, candidate=index, call=payload))


def track_result(task, track, budget, entry, native_format='ScoreData', model=None):
    if model is not None and (model['lineage'] != entry['lineage'] or task['task_id'] != entry['id']):
        raise ValueError('track identity')
    if (entry['budget'] != budget or budget['track'] != track or budget['tools'] != TOOLS[track]
            or budget['max_events'] != task['budget']['max_events']
            or type(budget['candidates']) is not int or budget['candidates'] < 1
            or len(entry['candidates']) != budget['candidates'] or len(entry['calls']) != budget['candidates']
            or (track == 'feedback_repair' and budget['candidates'] != 2)):
        raise ValueError('candidate budget')
    request = digest(task_request(task, budget))
    if entry['request'] != request:
        raise ValueError('track prompt')
    if model is not None:
        for index, call in enumerate(entry['calls']):
            if 'binding' in call and call['binding'] != call_binding(model, entry['id'], track, index, call):
                raise ValueError('call identity mismatch')
        if any('binding' not in call for call in entry['calls']):
            raise KeyError('binding')
    usage = Counter()
    outcomes = []
    incomplete = False
    feedback = None
    for index, (score, call) in enumerate(zip(entry['candidates'], entry['calls'], strict=True)):
        if call['request'] != request or call['score_sha256'] != digest(score):
            raise ValueError('call binding')
        if any(type(call[k]) is not int or call[k] < 0 for k in USAGE):
            raise ValueError('call usage')
        usage.update({k:call[k] for k in USAGE})
        if track == 'feedback_repair' and index == 1 and call['feedback'] != digest(feedback):
            raise ValueError('feedback mismatch')
        verify_response(call.get('native'), score, native_format)
        if call['status'] != 'returned':
            if score is not None or call['status'] not in ('infrastructure','invalid','refused','timeout'):
                raise ValueError('call status')
            incomplete |= call['status'] == 'infrastructure'
            outcomes.append(0)
            continue
        if not isinstance(score, dict) or digest(call['roundtrip']) != digest(score):
            raise ValueError('adapter roundtrip')
        audit = score_response(task, score)
        feedback = audit['diagnostics']
        valid = (set(score) == {'voices','version'} and audit['status'] != 'parse_error'
                 and sum(map(len, score['voices'])) <= budget['max_events'])
        outcomes.append(int(valid and audit['success']))
    if track == 'tool_assisted':
        choice = next((j for j, value in enumerate(outcomes) if value), 0)
    else:
        choice = 1 if track == 'feedback_repair' else 0
    if type(entry['selected']) is not int or entry['selected'] != choice:
        raise ValueError('track selection')
    if entry['lost_fields'] != []:
        raise ValueError('lost fields')
    exceeded = usage['elapsed_ns'] > budget['max_seconds_per_task']*10**9
    if 'max_tokens' in budget:
        exceeded |= usage['tokens'] > budget['max_tokens']
    return dict(success=int(not exceeded and outcomes[choice]), usage=dict(usage), incomplete=incomplete,
                calls=len(outcomes), over_budget=exceeded)


def fairness(rows, tasks, roster, settings, tracks, dif, sources=None):
    models = {m['lineage']: m for m in roster}
    formats = {m['lineage']: m.get('native_format', 'ScoreData') for m in roster}
    missing, failures = [], []
    if not rows or any(r['audit']['success']=='infrastructure' for r in rows):
        missing.append('incomplete response roster')
    if not dif or dif.get('status') == '证据不足':
        missing.append('independent DIF checks')
    elif dif.get('status') != '通过':
        failures.append('independent DIF checks')
    assigned = {(m['lineage'], k) for m in roster for k in m['assigned']}
    if len(rows)!=len(assigned) or {(r['lineage'],r['id']) for r in rows}!=assigned:
        missing.append('incomplete response roster')
    common = set.intersection(*(set(m['assigned']) for m in roster)) if roster else set()
    if not common or len(roster)<2:
        missing.append('common items')
    universe = {k for k,t in tasks.items() if t['split'] in ('reference','target')}
    support = {}
    for model in roster:
        extra = universe-set(model['assigned'])
        unavailable = model.get('unsupported', None if extra else [])
        if unavailable is None:
            missing.append('unsupported tasks:'+model['lineage'])
        support[model['lineage']] = dict(total=len(universe), assigned=len(model['assigned']),
            planned=len(extra)-len(unavailable) if unavailable is not None else None,
            unsupported=len(unavailable) if unavailable is not None else None,
            unsupported_fraction=len(unavailable)/len(universe) if universe and unavailable is not None else None)
    expected = {(m['lineage'], k) for m in roster for k in common}
    comparison = [r for r in rows if r['id'] in common]
    raw = tracks.get('raw', [])
    by_key = {(r.get('lineage'), r.get('id')): r for r in raw if isinstance(r, dict)}
    if len(raw)!=len(expected) or by_key.keys()!=expected:
        missing.append('raw adapter logs')
    else:
        for row in comparison:
            key = row['lineage'], row['id']
            record, response = by_key[key], row['response']
            if (record.get('request')!=response['request'] or record.get('lost_fields')!=[]
                    or record.get('score_sha256')!=digest(response['score'])
                    or 'roundtrip' not in record or digest(record['roundtrip'])!=digest(response['score'])):
                failures.append('raw adapter roundtrip:'+':'.join(key))
            try:
                verify_response(record.get('native'), response['score'], formats[row['lineage']])
            except (KeyError, TypeError, ValueError, ArithmeticError) as error:
                failures.append('raw adapter roundtrip:'+':'.join(key)+':'+str(error))
    native_summary = None
    native_package = tracks.get('native_io')
    native_registration = settings.get('native_io')
    if not native_package or not native_registration or sources is None:
        missing.append('native format roundtrip evidence')
    else:
        source_map = {source['id']: source for source in sources}
        registered_ids = native_registration.get('sources', []) if isinstance(native_registration, dict) else []
        if (not isinstance(registered_ids, list) or not registered_ids
                or any(name not in source_map for name in registered_ids)):
            missing.append('native format source roster')
        else:
            try:
                native_summary = verify_native_io(native_package, [source_map[name] for name in registered_ids],
                                                  native_registration)
            except (KeyError, TypeError, ValueError) as error:
                failures.append('native format roundtrip:'+str(error))
    totals = {'raw':dict(n=len(comparison), calls=len(comparison), successes=sum(r['audit']['success']==1 for r in comparison),
                         usage={k:sum(r['response'][k] for r in comparison) for k in USAGE})}
    for track in REGISTRY['tracks']:
        if track == 'raw':
            continue
        entries = tracks.get(track, [])
        budget = settings.get('track_budgets', {}).get(track)
        if not budget or not entries or len(entries)!=len(expected) or {(r['lineage'],r['id']) for r in entries}!=expected:
            missing.append(track)
            continue
        checked = []
        for entry in entries:
            try:
                model = models[entry['lineage']]
                observed = track_result(tasks[entry['id']], track, budget, entry, formats[entry['lineage']], model)
            except KeyError as exc:
                missing.append(f'{track} log:{exc}')
                continue
            except (ValueError, TypeError, ArithmeticError) as exc:
                failures.append(f'{track}:{entry["lineage"]}:{entry["id"]}:{exc}')
                continue
            if observed['incomplete']:
                missing.append('incomplete calls:'+track)
            checked.append(observed)
        totals[track] = dict(n=len(checked), calls=sum(r['calls'] for r in checked),
                             successes=sum(r['success'] for r in checked), over_budget=sum(r['over_budget'] for r in checked),
                             usage={k:sum(r['usage'][k] for r in checked) for k in USAGE})
    return dimension(dict(n=len(rows), registered=len(roster), common=len(common), comparison_n=len(comparison),
                          common_digest=digest(sorted(common)), support=support, tracks=totals,
                          native_formats=formats, native_io=native_summary), sorted(set(missing)), failures)
