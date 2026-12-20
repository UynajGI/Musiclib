from collections import defaultdict

from ..benchmark import digest
from .bank import key, score_response
from .report import dimension


KINDS = ('legal', 'violation', 'boundary', 'missing', 'outside')


def boundary(task, score, rule, found, case):
    plan = task['input']['plan']
    if rule == 'range':
        return any(key(e) in plan['parts'][part] for part,voice in zip(plan['names'],score['voices'],strict=True)
                   for e in voice if key(e) is not None)
    if rule == 'steps' and task['input'].get('development'):
        pitches = [key(e) for e in score['voices'][0]]
        return any(abs(a-b)==2 for a,b in zip(pitches,pitches[1:]))
    if case.get('check') is None or not case.get('criterion'):
        return False
    return any(digest(r)==case['check'] for r in found['checks'])


def check_case(task, rule, case, score):
    kind = case['kind']
    result = score_response(task, score)
    found = next((v for v in result['program'] if v['rule_id']==rule),None)
    if kind == 'missing':
        accepted = result['status']=='parse_error' or bool(found and found['layer']=='uncheckable')
    elif not found:
        accepted = False
    elif kind == 'outside':
        accepted = found['layer']=='not_applicable' and not found['applicable'] and found['valid'] is None
    elif kind == 'violation':
        accepted = found['applicable'] and found['valid'] is False and not result['success']
    else:
        accepted = found['applicable'] and found['valid'] is True and bool(result['success'])
        if kind == 'boundary' and accepted:
            accepted = boundary(task,score,rule,found,case)
    return dict(id=task['task_id'], work=task['source_group'], rule=rule, kind=kind, matched=accepted,
                score=digest(score), status=result['status'], audit=digest(result),
                layer=found['layer'] if found else None, checks=found['coverage'] if found else 0)


def verify_rules(tasks, settings, scores):
    required = {rule for t in tasks.values() if t['split'] in ('reference','target') for rule in t['rules']}
    missing, failures, checked = [], [], []
    seen = defaultdict(set)
    if not required:
        missing.append('registered hard rules')
    for case in settings.get('rule_cases', []):
        rule, kind, name, sha = (case[k] for k in ('rule','kind','id','score'))
        task = tasks.get(name)
        if (not task or task['split'] not in ('dev','ood') or rule not in task['rules']
                or rule not in required or kind not in KINDS):
            failures.append('rule registration:'+str(name))
            continue
        if sha not in scores:
            missing.append('rule score:'+sha)
            continue
        if digest(scores[sha]) != sha:
            failures.append('rule score binding:'+sha)
            continue
        row = check_case(task,rule,case,scores[sha])
        checked.append(row)
        seen[rule].add(kind)
        if not row['matched']:
            failures.append('rule result:'+rule+':'+kind+':'+name)
    for rule in sorted(required):
        missing.extend(rule+':'+k for k in KINDS if k not in seen[rule])
    return dimension(dict(required=len(required)*len(KINDS), covered=sum(map(len,seen.values())),
                          matched=sum(r['matched'] for r in checked), cases=checked), missing, failures)
