import random
from collections import defaultdict
from itertools import product

from Services.Composer.composer import _midi_pitch, build_score, score_events, validate_score
from Services.Composer.generator_plan import Plan, bar_at, boundary
from ..benchmark import _beat, _locate, add_composer_rule, audit_candidate, digest, make_task


SPLITS = ('train', 'dev', 'reference', 'target', 'ood')
KINDS = ('continuation', 'local_edit', 'constrained_generation')


def key(event):
    return _midi_pitch(event['pitch']) if event['pitch'] is not None else None


def signatures(score):
    validate_score(score)
    if any('id' not in event for voice in score['voices'] for event in voice):
        raise ValueError('missing stable event ID')
    score_events(score)
    yield 'file', digest(score)
    yield 'canonical', digest([[(event['pitch'], str(_beat(event['duration']))) for event in v] for v in score['voices']])
    for voice in score['voices']:
        for start in range(max(1, len(voice)-5)):
            window = voice[start:start+6]
            pitches = [key(e) for e in window]
            first = next((v for v in pitches if v is not None), 0)
            rhythm = [str(_beat(e['duration'])/_beat(window[0]['duration'])) for e in window]
            contour = [v-first if v is not None else None for v in pitches]
            yield 'motif', digest([contour, rhythm])
            if start == 0:
                yield 'prefix', digest([contour[:4], rhythm[:4]])


def edit_windows(record):
    specification = record.get('specification', {})
    window = specification.get('window')
    if window is None:
        if 'specification' in record or record.get('kind') != 'local_edit':
            return
        voice = record['score']['voices'][0]
        if len(voice) != 8:
            raise ValueError('invalid pilot edit window')
        durations = [_beat(e['duration']) for e in voice]
        window = dict(start=sum(durations[:3]), end=sum(durations[:5]))
    start, end = _beat(window['start']), _beat(window['end'])
    if not 0 <= start < end:
        raise ValueError('invalid edit window')
    for score in (record['score'], specification.get('input_score')):
        if score is None:
            continue
        voices = defaultdict(list)
        for vi, a, b, event in _locate(score).values():
            voices[vi].append((a, b, key(event)))
        events = []
        for vi, voice in voices.items():
            inside = [i for i, (a, b, _) in enumerate(voice) if start <= a < b <= end]
            if not inside:
                continue
            # Very short editable passages can be common even among unrelated works.
            context = 2 if len(inside) <= 2 else 0
            for a, b, p in voice[max(0, inside[0]-context):inside[-1]+1+context]:
                events.append((vi, a, b, p))
        if not events:
            raise ValueError('empty edit window')
        first = next((p for _, _, _, p in events if p is not None), 0)
        yield digest([(vi, str((a-start)/(end-start)), str((b-a)/(end-start)), p-first if p is not None else None)
                      for vi, a, b, p in events])


def source_graph(records):
    owners, collisions, windows, identities = {}, [], {}, {}
    parent = {}
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for r in records:
        name = r['id']
        if name in parent or r['split'] not in SPLITS or not name:
            raise ValueError('duplicate source or invalid split')
        parent[name] = name
        if not all(isinstance(r.get(k), str) and r[k].strip() for k in ('work', 'parent', 'collection', 'uri', 'license', 'permission')):
            raise ValueError('missing provenance')
        if r['origin'] not in ('synthetic', 'score', 'commission') or any(type(r[k]) is not bool for k in ('training', 'evaluation', 'redistribute')):
            raise ValueError('invalid rights record')
        if not r['evaluation'] or (r['split'] == 'train' and not r['training']) or digest(r['score']) != r['sha256']:
            raise ValueError('source not authorized or score digest mismatch')
        if (not isinstance(r.get('adaptations'), list)
                or any(not isinstance(work, str) or not work.strip() for work in r['adaptations'])):
            raise ValueError('invalid adaptation identifiers')
        for work in (r['work'], r['parent'], *r['adaptations']):
            prior = identities.setdefault(work.strip(), name)
            if root(prior) != root(name):
                parent[root(name)] = root(prior)
                collisions.append([name, prior, 'work'])
        # Frozen v3 archives count the original field-specific keys, including self-parent links.
        links = [('work', r['work']), ('parent', r['parent']), ('uri', r['uri'])]
        links.extend(('work', work) for work in r['adaptations'])
        links.extend(signatures(r['score']))
        for signature in edit_windows(r):
            prior, split = windows.setdefault(signature, (name, r['split']))
            if split != r['split']:
                collisions.append([name, prior, 'edit_window'])
        for signature in links:
            prior = owners.setdefault(signature, name)
            if prior != name and root(prior) != root(name):
                parent[root(name)] = root(prior)
                collisions.append([name, prior, signature[0]])
    components = defaultdict(list)
    for r in records:
        components[root(r['id'])].append(r['id'])
    if collisions:
        raise ValueError(f'one primary source per connected component required: {collisions[:5]}')
    return dict(components=dict(components), comparisons=len(owners), collisions=collisions)


def develops(pitches):
    if None in pitches or len(set(pitches)) < 3:
        return False
    return all(pitches[period:] != pitches[:-period] for period in range(1, len(pitches)//2+1))


def rhythm_catalog():
    bars = {False:defaultdict(list), True:defaultdict(list)}
    for bar in product(range(1,7), repeat=4):
        if sum(d>4 for d in bar) <= 1 and 6 <= sum(bar) <= 12:
            bars[max(bar)>4][sum(bar)].append(bar)
    return bars


def synthetic(count, seed):
    if count < 10:
        raise ValueError('need at least ten sources')
    rng = random.Random(seed)
    records, used, contours = [], set(), set()
    catalog = rhythm_catalog() if count > 100 else None
    scale = [55, 57, 59, 60, 62, 64, 65, 67, 69, 71, 72, 74, 76]
    for attempt in range(count*100):
        i = len(records)
        split = ('train', 'train', 'train', 'dev', 'dev', 'reference', 'reference', 'target', 'target', 'ood')[i%10]
        notes = [rng.choice(scale[2:-2])]
        for _ in range(7):
            notes.append(rng.choice([v for v in scale if abs(v-notes[-1]) <= 2]))
        if not develops(notes):
            continue
        contour = tuple(v-notes[0] for v in notes)
        if i < 100:
            pattern = [1, 1, 2, 3] if split != 'ood' else [1, 2, 2, 2]
            durations = [d for _ in range(2) for d in rng.sample(pattern, 4)]
        else:
            if contour in contours:
                continue
            widths = catalog[split == 'ood']
            options = widths[rng.choice(tuple(widths))]
            durations = rng.choice(options) + rng.choice(options)
        score = build_score([[dict(pitch=v, duration=[d, 1]) for v, d in zip(notes, durations)]])
        keys = set(signatures(score))
        if keys & used:
            continue
        used.update(keys)
        contours.add(contour)
        name = f'v3-{seed}-{attempt}'
        records.append(dict(id=name, work=name, parent=name, collection='generated', origin='synthetic',
                            adaptations=[], uri='urn:musiclib:'+name, license='project-generated', permission='generated-in-project',
                            training=split == 'train', evaluation=True, redistribute=split in ('train', 'dev'),
                            split=split, score=score, sha256=digest(score), kind=KINDS[i%3], level=('L1', 'L3')[i%2]))
        if len(records) == count:
            return records
    raise ValueError('source diversity exhausted')


def source_task(source, plan, **fields):
    split = source["split"]
    if split not in SPLITS or (split == "train" and source.get("training") is not True):
        raise ValueError("unauthorized source partition")
    # The v2 task builder accepts only train, dev and test.
    task = make_task(source["id"], source["kind"], plan, source_group=source["work"],
                     split="train" if split == "train" else "dev", training_allowed=split == "train",
                     redistribution_allowed=source.get("redistribute", False), license_id=source["license"],
                     source_uri=source["uri"], content_sha256=source["sha256"], version=3, **fields)
    task.update(split=split, source_split=split)
    return task


def imported_task(source):
    specification = source['specification']
    task = source_task(source, specification["plan"], rules=specification["rules"], harmony=specification["harmony"],
                       input_score=specification.get("input_score"), locked_event_ids=specification.get("locks"),
                       writable_window=specification.get("window"), domain=specification["tradition"])
    for field in ('durations','allowed_pitches','development'):
        if field in specification:
            task['input'][field] = specification[field]
    if 'development' in specification and type(specification['development']) is not bool:
        raise ValueError('development must be a boolean')
    if not score_response(task, source['score'])['success']:
        raise ValueError('invalid imported witness: '+source['id'])
    return task


def item(source):
    score = source['score']
    voice = score['voices'][0]
    notes = list(map(key, voice))
    durations = [_beat(e['duration']) for e in voice]
    kind = source['kind']
    if len(score['voices']) != 1 or len(notes) != 8 or None in notes or kind not in KINDS or source['level'] not in ('L1', 'L3'):
        raise ValueError('pilot requires eight sounding notes in a single voice')
    original = source.get('rhythm') == 'original'
    if original and (source['origin'] != 'score' or source['split'] != 'ood' or kind != 'continuation'):
        raise ValueError('original rhythm requires an OOD score continuation')
    if not original and (sum(durations[:4]) != sum(durations[4:]) or any(d.denominator != 1 for d in durations)):
        raise ValueError('two equal bars of integer quarter notes required')
    bars = [durations] if original else [durations[:4], durations[4:]]
    width = sum(bars[0])
    bounds = (min(notes)-2, max(notes)+2)
    plan = Plan(key='C major', meter=(width.numerator, 4*width.denominator), sections=[('A', len(bars))], parts={'lead': bounds})
    plan = plan.harmony(['I']).rhythm('lead', bars)
    rules = ['range']
    if source['level'] == 'L3':
        plan = add_composer_rule(plan, 'steps', 'melodic', 'lead', allowed=[-2, -1, 0, 1, 2])
        rules.append('steps')
    parent, window, locks = None, None, []
    if kind == 'continuation':
        parent = build_score([voice[:4]])
    if kind == 'local_edit':
        parent = build_score([voice])
        for k in (3, 4):
            parent['voices'][0][k]['pitch'] = build_score([[bounds[1]+1]])['voices'][0][0]['pitch']
        window = dict(start=int(sum(durations[:3])), end=int(sum(durations[:5])))
        locks = [e['id'] for i, e in enumerate(voice) if i not in (3, 4)]
    task = source_task(source, plan, rules=rules, input_score=parent, locked_event_ids=locks,
                       writable_window=window, harmony=['I']*len(bars))
    task['input'].update(durations=[[d.numerator, d.denominator] for d in durations], register=list(bounds),
                         event_ids=[e['id'] for e in voice], development=True)
    if not score_response(task, score)['success']:
        raise ValueError('invalid feasibility witness: '+source['id'])
    return task


def format_failure(task, score, path, problem):
    diagnostic = dict(task=task['task_id'], version=task['version'], rule='parse_error', expected='ScoreData v1',
                      actual=problem, path=path, locations=[], scope='format', applicability='returned ScoreData')
    try:
        score_hash = digest(score)
    except (TypeError, ValueError):
        score_hash = None
    return dict(success=0, split=task['split'], status='parse_error', score_hash=score_hash, program=[],
                diagnostics=[diagnostic], audit=None, certificate=None)


def score_response(task, score):
    if (task["split"] not in SPLITS or task.get("target") is not None or task.get("source_split") != task["split"]
            or task["rights"]["training_allowed"] is not (task["split"] == "train")):
        raise ValueError('invalid v3 task partition or exposed answer')
    if not isinstance(score, dict) or set(score) != {'version','voices'}:
        return format_failure(task, score, '$', 'expected inline ScoreData')
    if type(score['version']) is not int or score['version'] != 1:
        return format_failure(task, score, 'version', 'expected version 1')
    if not isinstance(score['voices'], list) or not score['voices']:
        return format_failure(task, score, 'voices', 'expected a nonempty list')
    paths = {}
    for vi, voice in enumerate(score['voices']):
        if not isinstance(voice, list) or not voice:
            return format_failure(task, score, f'voices[{vi}]', 'expected a nonempty voice')
        for ei, event in enumerate(voice):
            path = f'voices[{vi}][{ei}]'
            if not isinstance(event, dict):
                return format_failure(task, score, path, 'expected event object')
            for field in ('id','pitch','duration'):
                if field not in event:
                    return format_failure(task, score, path+'.'+field, 'missing '+field)
            eid = event['id']
            if not isinstance(eid, str) or not eid.strip() or not eid.isprintable():
                return format_failure(task, score, path+'.id', 'invalid event ID')
            if eid in paths:
                return format_failure(task, score, path+'.id', 'duplicate event ID first seen at '+paths[eid])
            paths[eid] = path+'.id'
            pitch = event['pitch']
            if pitch is not None and (not isinstance(pitch,dict) or pitch.get('letter') not in tuple('CDEFGAB')):
                return format_failure(task, score, path+'.pitch', 'invalid spelled pitch')
            try:
                validate_score(dict(version=1, voices=[[event]]))
            except (AttributeError, TypeError, ValueError, KeyError, ZeroDivisionError) as error:
                return format_failure(task, score, path, str(error))
    ids = list(paths)
    expected_ids = task['input'].get('event_ids')
    if expected_ids is not None and len(ids) == len(expected_ids):
        for actual, expected in zip(ids, expected_ids, strict=True):
            if actual != expected:
                return format_failure(task, score, paths[actual], 'expected registered event ID '+expected)
    result = audit_candidate(task if task["split"] == "train" else dict(task, split="dev"), score)
    if result.status == 'parse_error':
        return format_failure(task, score, '$', result.projection['error'])
    locations = _locate(score) if result.parseable and result.status != 'task_mismatch' else {}
    plan = task['input']['plan']
    parent = task['input'].get('score') or (plan.get('edit') or {}).get('score')
    original = _locate(parent) if parent else {}
    errors = list(result.counterexamples)
    if expected_ids is not None and len(ids) != len(expected_ids):
        errors.append(dict(kind='event_ids', expected=expected_ids, actual=ids))
    if result.parseable and locations and task['input'].get('development'):
        for voice in score['voices']:
            pitches = [key(e) for e in voice]
            if not develops(pitches):
                errors.append(dict(kind='development', events=[e['id'] for e in voice], actual=pitches))
    if not result.reward and not errors:
        errors.append(dict(kind=result.status, projection=result.projection,
                           failed_rules=[r['rule_id'] for r in result.rule_results
                                         if r['severity'] == 'hard' and r['valid'] is not True]))
    diagnostics = []
    for error in errors:
        refs = [error.get('event'), *error.get('event_ids', []), *error.get('events', [])]
        matched = [v for v in refs if isinstance(v, str) and (v in locations or v in original)]
        coordinates = []
        for eid in dict.fromkeys(matched):
            vi, start, end, _ = locations[eid] if eid in locations else original[eid]
            bar = bar_at(plan, start)
            coordinates.append(dict(event=eid, voice=vi, bar=bar+1, beat=str(start-boundary(plan, bar)+1),
                                    start=str(start), end=str(end), source='response' if eid in locations else 'input'))
        rule = error.get('rule', error['kind'])
        check = next((r for r in result.rule_results if r['rule_id'] == rule), None)
        applicability = (dict(applicable=check['applicable'], layer=check['layer'], coverage=check['coverage'])
                         if check else dict(task_type=task['task_type'], condition=error['kind']))
        expected = next((r for r in plan['rules'] if r['id'] == rule), dict(rule=rule, valid=True))
        if rule == 'range':
            expected = plan['parts']
        if rule == 'task_mismatch':
            expected = dict(voices=error['expected_voices'])
        if rule == 'silence':
            expected = dict(minimum_sounding_events=1)
            error = dict(error, sounding_events=0)
        if rule in ('form_length', 'return', 'phrase'):
            expected = dict(sections=plan['sections'], relation=error.get('link', error.get('section')),
                            length=error.get('expected'))
        elif 'expected' in error:
            expected = error['expected']
        diagnostics.append(dict(task=task['task_id'], version=task['version'], rule=rule, applicability=applicability,
                                expected=expected, actual=error, locations=coordinates,
                                scope='event' if coordinates else 'score'))
    return dict(success=int(bool(result.reward) and not errors), split=task['split'],
                status='failed' if errors and result.status=='passed' else result.status, score_hash=result.score_hash,
                program=result.rule_results, diagnostics=diagnostics, audit=result.audit,
                certificate=digest(result.certificate) if result.certificate else None)
