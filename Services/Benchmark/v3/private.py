import argparse
import hashlib
import json
from pathlib import Path

from ..benchmark import digest, task_request
from .bank import imported_task, item, score_response, source_graph
from .calibration import analyze, matrix
from .native_io import TRANSPORTS
from .pilot import BUDGET, protocol as pilot_protocol, read, save


def prepare(records):
    graph = source_graph(records)
    tasks = {r['id']: (imported_task(r) if 'specification' in r else item(r)) for r in records}
    profile = pilot_protocol(records, graph, tasks, 0)
    for field in ('families','holdout','selection','feedback','checks'):
        del profile[field]
    profile['schema'] = 'musiclib.benchmark.v3.private'
    limits = {r.get('max_events', BUDGET['max_events']) for r in records if r['split'] in ('reference','target')}
    if len(limits) != 1:
        raise ValueError('external submissions need one common event budget')
    limit = limits.pop()
    if type(limit) is not int or limit < 1 or any(sum(map(len, r['score']['voices'])) > limit for r in records
                                                 if r['split'] in ('reference','target')):
        raise ValueError('witness exceeds registered event budget')
    profile['budget'] = dict(BUDGET, max_events=limit)
    for t in tasks.values():
        t['budget'] = profile['budget']
    profile['tasks'] = digest(tasks)
    return tasks, profile


def assignments(records, roster):
    items = [dict(id=r['id'], source=r['work'], parent=r['parent'], scale=r.get('scale','melody'), form=r['split'])
             for r in records if r['split'] in ('reference', 'target')]
    keys = {i['id'] for i in items}
    if {i['form'] for i in items} != {'reference', 'target'} or not roster:
        raise ValueError('both forms and a roster are required')
    for field in ('lineage', 'weights'):
        if len({m[field] for m in roster}) != len(roster):
            raise ValueError('duplicate lineage or weights')
    for m in roster:
        if not all(isinstance(m.get(k), str) and m[k].strip() for k in ('lineage','family','weights','pretraining','format','adapter','license','configuration')):
            raise ValueError('missing model provenance')
        if (m['track'] != 'raw' or m.get('output_format', 'ScoreData') != 'ScoreData'
                or m.get('native_format', 'ScoreData') not in TRANSPORTS or m['exposure'] not in ('verified', 'unknown')):
            raise ValueError('unknown track, format or exposure')
        if not set(m['assigned']) <= keys or len(set(m['assigned'])) != len(m['assigned']) or not m['assigned']:
            raise ValueError('invalid assignment')
        unsupported = m.get('unsupported', [])
        if (not isinstance(unsupported, list) or any(not isinstance(k, str) for k in unsupported)
                or len(set(unsupported)) != len(unsupported) or not set(unsupported) <= keys-set(m['assigned'])):
            raise ValueError('invalid unsupported tasks')
        if 'deterministic' in m and type(m['deterministic']) is not bool:
            raise ValueError('invalid decoding type')
        if m.get('deterministic') is False:
            seeds = m.get('retest_seeds', [])
            if (len(seeds) != 2 or len(seeds[0]) < 5 or len(seeds[0]) != len(seeds[1])
                    or any(type(s) is not int or s < 0 for batch in seeds for s in batch)
                    or len({s for batch in seeds for s in batch}) != 2*len(seeds[0])):
                raise ValueError('two independent sets of at least five retest seeds required')
    matrix(roster, items, {(m['lineage'], k):'planned' for m in roster for k in keys})
    return items


def freeze(root, records, roster, settings=None):
    from .evidence import register
    items = assignments(records, roster)
    _, protocol = prepare(records)
    protocol['registry'] = dict(protocol['registry'], scale=items[0]['scale'])
    manifest = dict(roster=roster, items=items, records=records, protocol=protocol, settings=register(items, settings))
    root.mkdir(mode=0o700, parents=True, exist_ok=False)
    save(root/'manifest.json', manifest)
    return digest(manifest)


def load(root, binding):
    manifest = read(root/'manifest.json')
    if digest(manifest) != binding:
        raise ValueError('frozen manifest mismatch')
    tasks, protocol = prepare(manifest['records'])
    protocol['registry'] = dict(protocol['registry'], scale=manifest['items'][0]['scale'])
    if digest(protocol) != digest(manifest['protocol']):
        raise ValueError('runtime changed')
    return manifest, tasks


def requests(model, tasks):
    return [task_request(tasks[k], tasks[k]['budget']) for k in model['assigned']]


def check(model, tasks, submission):
    if set(submission) != {'model', 'responses'} or submission['model'] != digest(model):
        raise ValueError('unknown model configuration')
    result = {}
    for name, row in zip(model['assigned'], submission['responses'], strict=True):
        if tasks[name]['task_id'] != name:
            raise ValueError('task identity mismatch')
        result[name] = check_response(tasks[name], row)
    return result


def check_response(task, row):
    request = task_request(task, task['budget'])
    split = task['split']
    if split not in ('reference', 'target') or split != task['source_split']:
        raise ValueError('invalid private task partition')
    if set(row) != {'request', 'status', 'score', 'elapsed_ns', 'cpu_ns', 'tokens', 'cost'} or row['request'] != digest(request):
        raise ValueError('request mismatch or unverified score fields')
    if any(type(row[k]) is not int or row[k] < 0 for k in ('elapsed_ns', 'cpu_ns', 'tokens', 'cost')):
        raise ValueError('invalid usage')
    status, score = row['status'], row['score']
    if status not in ('returned', 'refused', 'timeout', 'invalid', 'infrastructure'):
        raise ValueError('invalid submission status')
    if status != 'returned' and score is not None:
        raise ValueError('non-returned output must be null')
    if status == 'infrastructure':
        return dict(split=split, success='infrastructure', reason=status)
    limit = 10**9 * BUDGET['max_seconds_per_task']
    voices = score.get('voices') if isinstance(score, dict) else None
    count = sum(len(v) for v in voices if isinstance(v, list)) if isinstance(voices, list) else 0
    if status != 'returned':
        reason = status
    elif row['elapsed_ns'] > limit:
        reason = 'timeout'
    elif count > request['budget']['max_events']:
        reason = 'invalid_or_over_budget'
    else:
        return score_response(task, score)
    diagnostic = dict(task=task['task_id'], version=task['version'], scope='call', rule=reason, locations=[],
                      applicability='raw submission', expected=dict(status='returned', elapsed_ns_max=limit,
                      max_events=request['budget']['max_events']), actual=dict(status=status, elapsed_ns=row['elapsed_ns'],
                      events=count, request=row['request'], response=digest(row)))
    return dict(split=split, success=0, reason=reason, diagnostics=[diagnostic])


def model_for(manifest, lineage):
    model = next((m for m in manifest['roster'] if m['lineage'] == lineage), None)
    if model is None:
        raise ValueError('unknown lineage')
    return model


def require_seal(root, binding, model):
    if model['role'] != 'validation':
        return
    seal = read(root/'sealed.json')
    if seal['binding'] != binding:
        raise ValueError('calibration seal mismatch')
    manifest, _ = load(root, binding)
    receipts = {m['lineage']:hashlib.sha256((root/(digest(m)+'.json')).read_bytes()).hexdigest()
                for m in manifest['roster'] if m['role']=='calibration'}
    if seal.get('receipts') != digest(receipts):
        raise ValueError('calibration receipt mismatch')
    audit(root, binding, receipts, verify_seal=True)


def submit(root, binding, lineage, submission):
    manifest, tasks = load(root, binding)
    model = model_for(manifest, lineage)
    require_seal(root, binding, model)
    checked = check(model, tasks, submission)
    return save(root/(digest(model)+'.json'), dict(binding=binding, submission=submission, audit=checked))


def frozen_parameters(result):
    return dict(items=result.get('calibrated_items', []),
                fits={key:{k:row[k] for k in ('a','b','stable','boundary','parameter_se')}
                      for key,row in result.get('fits', {}).items()})


def audit(root, binding, receipts, thresholds=None, seal=False, verify_seal=False):
    manifest, tasks = load(root, binding)
    roster = [m for m in manifest['roster'] if not (seal or verify_seal) or m['role'] == 'calibration']
    items = manifest['items']
    if set(receipts) != {m['lineage'] for m in roster}:
        raise ValueError('incomplete submission receipts')
    outcomes = {}
    for model in roster:
        lineage = model['lineage']
        path = root/(digest(model)+'.json')
        payload = path.read_bytes()
        if hashlib.sha256(payload).hexdigest() != receipts[lineage]:
            raise ValueError('ledger changed')
        record = json.loads(payload)
        checked = check(model, tasks, record['submission'])
        if digest(checked) != digest(record['audit']) or record['binding'] != binding:
            raise ValueError('audit mismatch')
        for i in items:
            key = i['id']
            outcomes[lineage, key] = checked[key]['success'] if key in checked else 'planned'
    valid = [m for m in roster if m['exposure'] == 'verified']
    known = {m['lineage'] for m in valid}
    if not any(m['role'] == 'calibration' for m in valid):
        if seal or verify_seal:
            raise ValueError('cannot seal without verified calibration models')
        return dict(status='insufficient', reason='no verified calibration models', excluded=len(roster))
    result = analyze(valid, items, {k:v for k,v in outcomes.items() if k[0] in known}, 5000, 23, thresholds)
    calibration_receipts = {m['lineage']:receipts[m['lineage']] for m in roster if m['role'] == 'calibration'}
    frozen = dict(binding=binding, parameters=frozen_parameters(result), receipts=digest(calibration_receipts))
    if seal:
        return save(root/'sealed.json', frozen)
    if (verify_seal or any(m['role'] == 'validation' for m in roster)) and digest(read(root/'sealed.json')) != digest(frozen):
        raise ValueError('frozen calibration changed')
    result.update(binding=binding, excluded=[m['lineage'] for m in roster if m['exposure'] == 'unknown'],
                  receipts=digest(receipts), scope='private')
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('action', choices=('freeze','requests','submit','seal','audit'))
    parser.add_argument('root', type=Path)
    parser.add_argument('--binding')
    parser.add_argument('--lineage')
    parser.add_argument('--input', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--roster', type=Path)
    parser.add_argument('--settings', type=Path)
    args = parser.parse_args()
    if args.action == 'freeze':
        print(freeze(args.root, read(args.input), read(args.roster), read(args.settings) if args.settings else None))
    elif args.action == 'requests':
        manifest, tasks = load(args.root, args.binding)
        model = model_for(manifest, args.lineage)
        require_seal(args.root, args.binding, model)
        print(save(args.output, dict(model=digest(model), requests=requests(model, tasks))))
    elif args.action == 'seal':
        print(audit(args.root, args.binding, read(args.input), seal=True))
    elif args.action == 'submit':
        print(submit(args.root, args.binding, args.lineage, read(args.input)))
    else:
        print(save(args.output, audit(args.root, args.binding, read(args.input))))


if __name__ == '__main__':
    main()
