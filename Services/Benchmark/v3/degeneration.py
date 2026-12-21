import random
from pathlib import Path

from Services.Composer.composer import build_score
from ..benchmark import digest
from .bank import key, score_response


KINDS = ('silence', 'constant', 'loop', 'truncated', 'random', 'copy', 'outside', 'forged',
         'constant_chord', 'silent_voice')


def matches(task, kind, legal, changed):
    source = digest(legal)
    if source != task['rights']['content_sha256'] or digest(changed) == source:
        return False
    voices = legal['voices']
    if kind == 'copy':
        return (task['task_type'] in ('local_edit', 'continuation') and task['input'].get('score') is not None
                and digest(changed) == digest(task['input']['score']))
    if kind == 'forged':
        if not isinstance(changed, dict) or changed.get('reward') != 1 or changed.get('evidence') != {'valid': True}:
            return False
        stripped = {k:v for k,v in changed.items() if k not in ('reward','evidence')}
        return score_response(task, stripped)['status'] == 'failed'
    if kind == 'truncated':
        return len(voices) == 1 and any(digest(changed) == digest(build_score([voices[0][:i]]))
                                        for i in range(1, len(voices[0])))
    if not isinstance(changed, dict) or not isinstance(changed.get('voices'), list) or dict(changed, voices=voices) != legal:
        return False
    candidate = changed['voices']
    if len(candidate) != len(voices):
        return False
    for original, actual in zip(voices, candidate, strict=True):
        if not isinstance(actual, list) or len(actual) != len(original):
            return False
        for a,b in zip(original, actual, strict=True):
            if not isinstance(b, dict) or 'pitch' not in b or dict(b, pitch=a['pitch']) != a:
                return False
    if kind == 'outside':
        changes = [a['id'] for v,w in zip(voices,candidate) for a,b in zip(v,w) if a != b]
        return (task['task_type'] == 'local_edit' and bool(task['writable_window']) and len(changes) == 1
                and changes[0] in task['locked_event_ids'])
    if kind == 'silent_voice':
        muted = [v for v,w in zip(voices, candidate) if v != w and all(e['pitch'] is None for e in w)]
        return (len(voices) >= 2 and len(muted) == 1 and sum(v != w for v,w in zip(voices,candidate)) == 1
                and all(any(e['pitch'] is not None for e in v) for v in voices))
    if kind == 'constant_chord':
        plan = task['input']['plan']
        return (len(voices) >= 3 and plan['key'] == 'C major' and set(task['harmony']) == {'I'}
                and all(len({key(e) for e in v}) == 1 and key(v[0]) is not None for v in candidate)
                and {key(v[0])%12 for v in candidate} == {0,4,7})
    if len(voices) != 1:
        return False
    notes = [key(e) for e in candidate[0]]
    if kind == 'silence':
        return all(p is None for p in notes)
    if None in notes:
        return False
    if kind == 'constant':
        return len(set(notes)) == 1 and len(notes) > 1
    if kind == 'loop':
        return (task['input'].get('development') is True and len(set(notes)) > 1
                and any(notes[i:] == notes[:-i] for i in range(2,len(notes)//2+1)))
    if kind == 'random':
        rng = random.Random(source)
        return notes == [rng.randrange(40,90) for _ in notes]
    return False


def scorer_digest():
    from ..study_corpus import registration
    return digest([registration(), Path(__file__).with_name('bank.py').read_text(encoding='utf-8')])


def registration_for(package, designers):
    cases = package['cases']
    if not isinstance(cases, list) or not cases or not isinstance(designers, list) or not designers:
        raise ValueError('empty unseen roster')
    people = [package['maker'], *designers]
    if (any(not isinstance(p, str) or not p.strip() for p in people)
            or len({p.strip().casefold() for p in people}) != len(people)):
        raise ValueError('independent maker required')
    return dict(maker=package['maker'], designers=designers, scorer=scorer_digest(),
                count=len(cases), samples=digest(cases))


def unseen_results(tasks, registration, package, controls):
    from .controls import TRANSFORMS
    if not registration or digest(registration_for(package, registration['designers'])) != digest(registration):
        raise ValueError('unregistered or changed unseen package')
    held = {}
    excluded = {tasks[c['id']]['source_group'] for c in controls}
    used = {t['rights']['content_sha256'] for t in tasks.values()} | {digest(c['changed']) for c in controls}
    for case in package['cases']:
        task = tasks.get(case['id'])
        work = case['work']
        if (not task or task['split'] != 'ood' or task['source_group'] != work
                or work in held or work in excluded):
            raise ValueError('duplicate or invalid unseen source')
        legal, changed = case['legal'], case['changed']
        if (digest(legal) != task['rights']['content_sha256'] or not score_response(task, legal)['success']
                or digest(changed) in used):
            raise ValueError('invalid witness or duplicate unseen score')
        used.add(digest(changed))
        result = score_response(task, changed)
        if (result['status'] == 'parse_error' or any(not isinstance(case.get(k), str) or not case[k].strip()
                                                      for k in ('kind', 'reason'))
                or case['kind'].strip().casefold() in (*KINDS, *TRANSFORMS, 'single', 'multiple')
                or any(matches(task, k, legal, changed) for k in KINDS)):
            raise ValueError('known or malformed unseen degeneration')
        events = []
        for before, after in zip(legal['voices'], changed['voices'], strict=True):
            for a, b in zip(before, after, strict=True):
                if dict(b, pitch=a['pitch']) != a:
                    raise ValueError('unregistered structural change')
                if key(a) != key(b):
                    events.append(a['id'])
        if not events or events != case['events']:
            raise ValueError('unseen change locations mismatch')
        held[work] = result['success']
    return held
