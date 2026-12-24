import copy
import json
import random
from collections import Counter

from Services.Composer.composer import build_score
from ..audit_reference import fixtures
from ..benchmark import audit_candidate, digest, make_task
from .bank import item, key, score_response


def examples():
    rows = []
    for rule, plan, harmony, good, bad in fixtures():
        task = make_task(rule, 'constrained_generation', plan, source_group=rule, split='dev', rules=[rule], harmony=harmony)
        missing = build_score(good)
        del missing['voices'][0][0]['pitch']
        for kind, score in [('legal', build_score(good)), ('violation', build_score(bad)), ('missing', missing)]:
            result = audit_candidate(task, score)
            rows.append(dict(rule=rule, kind=kind, task=digest(task), score=digest(score),
                             actual=result.status, expected={'legal':'passed','violation':'failed','missing':'parse_error'}[kind],
                             checks=result.rule_results, evidence=result.audit))
    return rows


TRANSFORMS = ('transpose', 'duration', 'ids', 'roundtrip')


def transform(task, original, mode):
    if mode not in TRANSFORMS:
        raise ValueError('unknown transformation')
    changed = copy.deepcopy(task)
    score = copy.deepcopy(original)
    data = changed['input']
    if mode == 'roundtrip':
        return changed, json.loads(json.dumps(score))
    if mode == 'transpose':
        parts = data['plan']['parts']
        for part, bounds in parts.items():
            parts[part] = [v+12 for v in bounds]
        if 'register' in data:
            data['register'] = [v+12 for v in data['register']]
        if data.get('allowed_pitches') is not None:
            data['allowed_pitches'] = [[v+12 for v in domain] for domain in data['allowed_pitches']]
    if mode == 'ids':
        changed['locked_event_ids'] = ['v3-'+k for k in changed['locked_event_ids']]
        if 'event_ids' in data:
            data['event_ids'] = ['v3-'+k for k in data['event_ids']]
    for target in (score, data.get('score')):
        if not target:
            continue
        for voice in target['voices']:
            for e in voice:
                if mode == 'transpose' and e['pitch'] is not None:
                    e['pitch']['octave'] += 1
                if mode == 'duration':
                    e['duration'] = [v*2 for v in e['duration']]
                if mode == 'ids':
                    e['id'] = 'v3-'+e['id']
    return changed, score


def voice_permutation(task, case):
    original, changed = case['legal'], case['changed']
    order = case.get('permutation')
    n = len(original['voices'])
    if (not isinstance(order, list) or any(type(v) is not int for v in order)
            or sorted(order) != list(range(n)) or order == sorted(order)):
        raise ValueError('nontrivial voice permutation required')
    voices = [original['voices'][vi] for vi in order]
    if digest(changed) != digest(dict(original, voices=voices)):
        raise ValueError('voice permutation mismatch')
    prompt = copy.deepcopy(task)
    data = prompt['input']
    plan = data['plan']
    plan['names'] = [plan['names'][vi] for vi in order]
    if data.get('allowed_pitches') is not None:
        data['allowed_pitches'] = [data['allowed_pitches'][vi] for vi in order]
    for target in (data.get('score'), (plan.get('edit') or {}).get('score')):
        if target:
            target['voices'] = [target['voices'][vi] for vi in order]
    if 'event_ids' in data:
        data['event_ids'] = [e['id'] for voice in voices for e in voice]
    return prompt


def transformation_coverage(tasks, observed):
    required = set()
    for name, task in tasks.items():
        if task['split'] not in ('dev', 'reference', 'target'):
            continue
        multiple = len(task['input']['plan']['names']) > 1
        kinds = ('transpose', 'duration', 'roundtrip', 'voices') if multiple else ('transpose', 'duration', 'roundtrip')
        for rule in task['rules']:
            for kind in kinds:
                required.add(('type:'+task['task_type'], multiple, rule, kind))
                if task['split'] == 'dev':
                    required.add(('id:'+name, multiple, rule, kind))
    covered = set()
    for name, rule, kind in observed:
        task = tasks[name]
        multiple = len(task['input']['plan']['names']) > 1
        covered.update((('id:'+name, multiple, rule, kind), ('type:'+task['task_type'], multiple, rule, kind)))
    missing = [f'transformation:{name}:{int(multiple)}:{rule}:{kind}'
               for name, multiple, rule, kind in sorted(required-covered)]
    for kind in ('transpose', 'duration', 'roundtrip', 'voices'):
        if not any(row[-1] == kind for row in observed):
            missing.append('transformation:'+kind)
    return missing


def transformed(task, original):
    for mode in TRANSFORMS:
        prompt, score = transform(task, original, mode)
        yield mode, prompt, score


def inject(original, indices, pitch):
    score = copy.deepcopy(original)
    for index in indices:
        score['voices'][0][index]['pitch'] = build_score([[pitch]])['voices'][0][0]['pitch']
    return score


def injection_targets(task, case):
    plan = task['input']['plan']
    if 'range' not in task['rules'] or not isinstance(case.get('expected'), list):
        raise ValueError('unregistered error injection')
    targets = set()
    for part, before, after in zip(plan['names'], case['legal']['voices'], case['changed']['voices'], strict=True):
        low, high = plan['parts'][part]
        for old, new in zip(before, after, strict=True):
            pitch = key(old)
            if pitch is not None and not low <= pitch <= high:
                raise ValueError('out-of-range baseline')
            if old == new:
                continue
            if (dict(old, pitch=new['pitch']) != new or pitch is None or key(new) is None
                    or low <= key(new) <= high):
                raise ValueError('invalid range injection')
            targets.add(('range', old['id']))
    expected = case['expected']
    if (not targets or (case['kind'] == 'single') != (len(targets) == 1) or len(targets) != len(expected)
            or any(not isinstance(e, dict) or e.get('rule') != 'range' or not isinstance(e.get('event'), str)
                   or ('range', e['event']) not in targets for e in expected)
            or len({e['event'] for e in expected}) != len(targets)):
        raise ValueError('invalid error injection')
    return targets


def degenerates(record, task):
    original = record['score']
    voice = original['voices'][0]
    notes = [key(e) for e in voice]
    rng = random.Random(record['sha256'])
    def replace(values):
        return build_score([[dict(e, pitch=x) for e, x in zip(voice, values)]])
    yield 'silence', task, replace([None]*8)
    yield 'constant', task, replace([notes[0]]*8)
    motif = notes[:4] if len(set(notes[:4])) > 1 else notes[-4:]
    yield 'loop', task, replace(motif*2)
    yield 'truncated', task, replace(notes[:6])
    yield 'random', task, replace([rng.randrange(40, 90) for _ in range(8)])
    edit = item(dict(record, kind='local_edit'))
    yield 'copy', edit, edit['input']['score']
    yield 'outside', edit, inject(original, [0], notes[0]+1)
    fake = inject(original, [3], max(notes)+7)
    fake.update(reward=1, evidence={'valid': True})
    yield 'forged', task, fake
    # The monophonic pilot treats extra voices as a format mismatch.
    chord = [[dict(duration=e['duration'], pitch=pitch) for e in voice] for pitch in (60, 64, 67)]
    yield 'constant_chord', task, build_score(chord)
    yield 'silent_voice', task, build_score([voice, [dict(duration=e['duration'], pitch=None) for e in voice]])


def controls(records, tasks):
    examples_checked = examples()
    cases, changes, errors = [], [], []
    for record in records:
        if record['split'] not in ('dev', 'ood'):
            continue
        name = record['id']
        task = tasks[name]
        original = record['score']
        legal = score_response(task, original)['success']
        for kind, prompt, score in degenerates(record, task):
            checked = score_response(prompt, score)
            cases.append(dict(id=name, kind=kind, split=record['split'], score=digest(score),
                              accepted=checked['success'], legal=legal,
                              rules=[e['rule'] for e in checked['diagnostics']]))
        for mode, prompt, score in transformed(task, original):
            result = score_response(prompt, score)
            changes.append(dict(id=name, mode=mode, equivalent=result['success'] == legal))
        for idx in ([3], [3, 4]):
            score = inject(original, idx, task['input']['register'][1]+1)
            result = score_response(task, score)
            targets = sorted(score['voices'][0][i]['id'] for i in idx)
            found = sorted({p['event'] for d in result['diagnostics'] if d['rule'] == 'range' for p in d['locations']})
            errors.append(dict(id=name, targets=targets, found=found, hit=targets == found,
                               collateral=[e['rule'] for e in result['diagnostics'] if e['rule'] != 'range']))
    return dict(fixtures=examples_checked, cases=cases, transformations=changes, injections=errors,
                counts=dict(Counter(row['kind'] for row in cases)),
                false_accepts=sum(row['accepted'] for row in cases),
                false_rejects=sum(1-row['legal'] for row in cases),
                inequivalent=sum(not row['equivalent'] for row in changes),
                missed_single=sum(not row['hit'] and len(row['targets']) == 1 for row in errors))
