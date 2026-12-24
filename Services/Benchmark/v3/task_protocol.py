from copy import deepcopy

from Services.Composer.generator_plan import Plan

from ..benchmark import digest
from .bank import format_failure
from .task_checks import audit_score, diagnostic
from .task_contract import (ERRORS, FIELDS, TASK_TYPES, MissingEvidence, assemble, label,
                            require, score_index)


_INVALID = (KeyError, AttributeError, TypeError, IndexError, ZeroDivisionError, OverflowError)


def _categories(task):
    score = task['input']['score']
    outcome = audit_score(task, score, None, True)
    issues = set()
    for item in outcome['diagnostics']:
        events = tuple(sorted(loc['event'] for loc in item['locations']))
        if not events or item['rule'] not in {*task['rules'], 'spelled_interval'}:
            raise MissingEvidence('unlocalized or undeclared input error: ' + item['rule'])
        issues.add((item['rule'], events))
    if not issues:
        raise MissingEvidence('no demonstrable input error')
    if task['task_type'] == 'error_repair':
        require(all(set(ids) - set(task['locked_event_ids']) for _,ids in issues), 'input error locked')
    return issues


def check_task(task):
    try:
        public = deepcopy(task)
        task_id = public.pop('task_id', None)
        require(isinstance(task_id, str) and task_id == digest(public), 'task fields or public digest mismatch')
        rebuilt = assemble(task['task_type'], task['split'], task['domain'], task['level'], task['difficulty'],
                           task['input'], task['rules'], task['harmony'], task['locked_event_ids'], task['writable_window'])
        rebuilt_public = deepcopy(rebuilt)
        rebuilt_public.pop('task_id', None)
        require(rebuilt_public == public, 'task fields or public digest mismatch')
        if task['task_type'] in ERRORS:
            _categories(task)
    except _INVALID as exc:
        raise ValueError('malformed task: ' + str(exc)) from exc
    return True


def adapter_request(task):
    check_task(task)
    return deepcopy(task)


def witness_response(record, task):
    """Convert a private reference record to the task's response schema."""
    check_task(task)
    require(isinstance(record, dict) and digest(record['score']) == record.get('sha256'),
            'private reference digest mismatch')
    kind = task['task_type']
    if kind == 'error_detection':
        source = task['input'].get('score')
        require(source is not None, 'error detection requires a private input score')
        source_index, reference_index = score_index(source), score_index(record['score'])
        require(source_index.keys() == reference_index.keys() and all(
                source_index[eid][:3] == reference_index[eid][:3]
                and (source_index[eid][3]['pitch'] is None) == (reference_index[eid][3]['pitch'] is None)
                for eid in source_index), 'detection witness changes the input event grid')
        errors = [dict(category=category, event_ids=list(event_ids))
                  for category, event_ids in sorted(_categories(task))]
        return dict(errors=errors)
    if kind == 'orchestration':
        instruments = record.get('instruments')
        require(isinstance(instruments, dict), 'orchestration witness requires private instruments')
        return dict(score=deepcopy(record['score']), instruments=deepcopy(instruments))
    return deepcopy(record['score'])


def _compile(record):
    spec = record['specification']
    kind = record['kind']
    require(kind in TASK_TYPES and isinstance(record['id'], str) and record['id'].strip(), 'invalid source')
    require(record['evaluation'] is True and (record['split'] != 'train' or record.get('training') is True),
            'unauthorized source')
    require(digest(record['score']) == record['sha256'], 'private reference digest mismatch')
    require(set(spec) <= (FIELDS - {'score'}) | {'rules', 'harmony', 'tradition', 'input_score', 'locks',
                                                 'window', 'difficulty', 'level'}, 'unknown specification field')
    level = spec.get('level', record.get('level'))
    difficulty = spec.get('difficulty', record.get('difficulty'))
    require(level == record.get('level', level) and difficulty == record.get('difficulty', difficulty),
            'conflicting level or difficulty')
    axes = record.get('axes', {})
    for name, value in [('task', kind), ('tradition', spec['tradition']), ('level', level)]:
        require(axes.get(name, value) == value, 'conflicting task axes')
    inputs = {k:spec[k] for k in FIELDS if k in spec}
    if isinstance(inputs['plan'], Plan):
        inputs['plan'] = inputs['plan'].data
    inputs['score'] = spec.get('input_score')
    task = assemble(kind, record['split'], spec['tradition'], level, difficulty, inputs, spec['rules'],
                    spec['harmony'], spec.get('locks', []), spec.get('window'))
    check_task(task)
    witness = record['score']
    if kind == 'error_detection':
        original = score_index(inputs['score'])
        reference = score_index(witness)
        require(original.keys() == reference.keys() and all(original[k][:3] == reference[k][:3]
                and (original[k][3]['pitch'] is None) == (reference[k][3]['pitch'] is None) for k in original),
                'unrelated detection witness')
    result = audit_score(task, witness, record.get('instruments'), False)
    if any(row['severity'] == 'hard' and not row['applicable'] for row in result['program']):
        raise MissingEvidence('inapplicable reference rule')
    if kind == 'error_detection':
        categories = _categories(task)
        observed = {(item['rule'], tuple(sorted(loc['event'] for loc in item['locations'])))
                    for item in result['diagnostics']}
        require(categories <= observed, 'detection witness lost declared input errors')
        return task
    if not result['success']:
        if any(row['severity'] == 'hard' and not row['applicable'] for row in result['program']):
            raise MissingEvidence('inapplicable reference rule')
        raise ValueError('invalid private reference: ' + ','.join(row['rule'] for row in result['diagnostics']))
    return task


def compile_task(record):
    try:
        return _compile(record)
    except _INVALID as exc:
        raise ValueError('invalid source record: ' + str(exc)) from exc


def _detection(task, response):
    require(isinstance(response, dict) and set(response) == {'errors'} and isinstance(response['errors'], list),
            'expected event_categories.v1')
    index = score_index(task['input']['score'])
    expected, observed = _categories(task), set()
    for issue in response['errors']:
        require(isinstance(issue, dict) and set(issue) == {'category', 'event_ids'}
                and label(issue['category']), 'invalid error category')
        events = issue['event_ids']
        require(isinstance(events, list) and events and all(label(e) and e in index for e in events)
                and len(set(events)) == len(events), 'invalid error location')
        pair = (issue['category'], tuple(sorted(events)))
        require(pair not in observed, 'duplicate error report')
        observed.add(pair)
    diagnostics, checks = [], []
    for pair in sorted(expected | observed):
        category, ids = pair
        match = pair in expected and pair in observed
        checks.append(dict(category=category, events=list(ids), valid=match))
        if not match:
            diagnostics.append(diagnostic(task, category, ids, index, 'input', pair in expected, pair in observed))
    success = expected == observed
    program = [dict(rule_id='event_categories', severity='hard', layer='program', applicable=True,
                    coverage=len(checks), checks=checks, valid=success, violations=[r for r in checks if not r['valid']])]
    return dict(success=int(success), split=task['split'], status='passed' if success else 'failed',
                score_hash=digest(response), diagnostics=diagnostics, program=program, audit=None, certificate=None)


def _repair(task, outcome):
    prior = _categories(task)
    current = {(d['rule'], tuple(sorted(loc['event'] for loc in d['locations']))) for d in outcome['diagnostics']}
    outcome['repair'] = {name:[dict(category=k, event_ids=list(ids)) for k,ids in sorted(pairs)]
                         for name,pairs in [('resolved', prior-current), ('remaining', prior & current),
                                            ('introduced', current-prior)]}


def _evaluate(task, response):
    kind = task['task_type']
    if kind == 'error_detection':
        return _detection(task, response)
    assignment = None
    score = response
    if kind == 'orchestration':
        require(isinstance(response, dict) and set(response) == {'score', 'instruments'},
                'expected instrument_assignment.v1')
        score, assignment = response['score'], response['instruments']
    outcome = audit_score(task, score, assignment, False)
    if kind == 'error_repair' and outcome['status'] not in ('task_mismatch', 'parse_error'):
        _repair(task, outcome)
    return outcome


def evaluate(task, response):
    check_task(task)
    kind = task['task_type']
    try:
        result = _evaluate(task, response)
    except (ValueError, *_INVALID) as exc:
        result = format_failure(task, response, '$', str(exc))
        result['diagnostics'][0]['expected'] = task['output']
    result.update(task_type=kind, missing_evidence=[], scope='hard_rules')
    if kind == 'free_generation':
        result['missing_evidence'] = ['distribution', 'style_annotation', 'blind_listening']
        result['dimensions'] = dict(legality=result['success'], distribution=None, style_annotation=None,
                                    blind_listening=None)
    if kind == 'style_transfer':
        result['missing_evidence'] = ['style_review']
    return result
