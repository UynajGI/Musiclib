import random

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
