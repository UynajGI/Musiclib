from __future__ import annotations

from itertools import combinations
from time import perf_counter

from . import composer as c
from .generator_plan import Grammar, boundary, pair, part_downbeats, q, rhythm_options, scale, section_bars
from .generator_rules import accepts, formal_rules, instances, parallel_rules
from .generator_harmony import analyze, harmony_constraints, harmony_parts, local_key, slot, spelled, tones, track
from .generator_structure import arrangement, counterpoint, instruments, pattern, phrase_rows, section_events, section_span, structural


def windows(score):
    return _windows([c._time_voice(v) for v in score['voices']])


def _windows(voices):
    points = sorted({x for line in voices for a, b, _ in line for x in (a, b)})
    indices = [0] * len(voices)
    rows = []
    for a, b in zip(points, points[1:]):
        active = []
        for vi, line in enumerate(voices):
            while indices[vi] < len(line) and line[indices[vi]][1] <= a:
                indices[vi] += 1
            if indices[vi] == len(line):
                continue
            e = line[indices[vi]][2]
            if e['pitch'] is not None:
                active.append(dict(voice=vi, id=e['id'], key=c._midi_pitch(e['pitch']), index=indices[vi]))
        rows.append(dict(start=pair(a), end=pair(b), active=active,
                         pairs=[[x['voice'], y['voice']] for x, y in combinations(active, 2)]))
    return rows


def performance_clock(score, bpm):
    return _performance_clock([c._time_voice(line) for line in score['voices']], bpm)


def _performance_clock(voices, bpm):
    times = {t: pair(60 * t / bpm) for t in {x for line in voices for a, b, _ in line for x in (a, b)}}
    return [dict(id=e['id'], voice=i, start=times[a][:], stop=times[b][:],
                 velocity=e.get('velocity', 80), pitch=e['pitch'])
            for i, line in enumerate(voices) for a, b, e in line]


def section_at(data, bar):
    for name, size in data['sections']:
        if bar < size:
            return name
        bar -= size
    raise ValueError('bar outside plan')


def derivations(data, part, bar):
    for entry in data['grammars']:
        if entry['part'] == part and bar in entry['bars']:
            g = Grammar(**entry['grammar'])
            context = dict(key=local_key(data, boundary(data, bar)), part=part, bar=bar, section=section_at(data, bar))
            yield entry, g.expand(context=context, optional=not entry['hard'])


def midi(event):
    return None if event['pitch'] is None else c._midi_pitch(event['pitch'])


def shape(line):
    return [(q(e['duration']), e.get('rest', e.get('pitch') is None)) for e in line]


def role_ok(role, k, target, chord, pcs, cfg):
    if k is None or role == 'R':
        return k is None and role == 'R'
    if role == 'A':
        return target is not None and (target - k) * cfg['direction'] in cfg['distance']
    if role == 'C':
        return k % 12 in chord
    if role == 'S':
        return k % 12 in pcs
    if role == 'L':
        return k % 12 in cfg['colours']
    return role == 'X'


def _matches(row, segment, chords, data, cfg):
    keys = [midi(e) for _,_,e in segment]
    return len(row['events']) == len(keys) and all(
        q(d) == q(segment[i][2]['duration']) and role_ok(role, keys[i], next((v for v in keys[i + 1:] if v is not None), None),
            chords[slot(data,segment[i][0])],scale(local_key(data,segment[i][0])),cfg)
        for i, (role, d) in enumerate(row['events']))


def _material(items, line, chords, data, last=None):
    if len(items) != len(line):
        return False
    for item, (a, _, e) in zip(items, line):
        k = midi(e)
        if item['rest'] != (k is None) or q(item['duration']) != q(e['duration']):
            return False
        if item.get('id') and item['id'] != e['id'] or 'fixed' in item and item['fixed'] != e:
            return False
        if 'pitch' in item and item['pitch'] != e['pitch'] or 'domain' in item and k not in item['domain']:
            return False
        if 'relative' in item:
            rel = item['relative']
            ref, value = rel['reference'], rel['value']
            direction, offset = rel.get('direction', 1), rel.get('offset', 0)
            if ref == 'previous':
                if last is None or k - last != direction * value:
                    return False
            else:
                choices = scale(local_key(data, a)) if ref == 'degree' else chords[slot(data, a)]
                if value > len(choices) or k % 12 != (direction * choices[value - 1] + offset) % 12:
                    return False
                if not 0 <= direction * (k - offset) <= 127:
                    return False
        if k is not None:
            last = k
    return True


def _native(cfg, line, issues):
    path, previous = [], None
    for a, _, e in line:
        if midi(e) is None:
            continue
        source = e.get('source')
        degree = source.get('degree') if isinstance(source, dict) else None
        pc = cfg['degrees'].get(degree)
        landing = a % q(cfg['cycle']) == 0
        ok = pc == midi(e) % 12 and (not landing or degree == cfg['landing'])
        allowed = []
        if previous:
            direction = 'ascending' if midi(e) >= previous[1] else 'descending'
            order = cfg[direction]
            if previous[0] in order:
                allowed = order[order.index(previous[0]):]
            ok = ok and degree in allowed
        path.append(dict(id=e['id'], onset=pair(a), degree=degree, key=midi(e), landing=landing,
                         allowed=allowed, valid=ok))
        if not ok:
            issues.append(dict(kind='native', event=e['id'], degree=degree))
        previous = degree, midi(e)
    if not path:
        issues.append(dict(kind='native_empty'))
    return path


def edit_fields(data, part, a, b):
    return {field for w in data['edit']['windows'] if w['part'] == part and q(w['start']) <= a and b <= q(w['end'])
            for field in w['fields']} - set(data['locks'].get(part, []))


def edit_errors(data, score, harmony):
    edit = data['edit']
    if not edit:
        return []
    issues = []
    old, new = {}, {}
    for events, catalog in ((edit['score'], old), (score, new)):
        for part, line in zip(data['names'], events['voices'], strict=True):
            for a, b, e in c._time_voice(line):
                catalog[e['id']] = part, a, b, e
    def allowed(part, a, b):
        return edit_fields(data, part, a, b)
    for eid in sorted(old.keys() | new.keys()):
        if eid not in old or eid not in new:
            part, a, b, _ = (old if eid in old else new)[eid]
            if not {'duration', 'onset', 'pitch', 'rest'} <= allowed(part, a, b):
                issues.append(dict(kind='edit_identity', event=eid))
            continue
        p, a, b, x = old[eid]
        t, u, v, y = new[eid]
        fields = allowed(p, a, b) & allowed(t, u, v)
        changed = {k for k in x.keys() | y.keys() if x.get(k) != y.get(k)}
        if a != u:
            changed.add('onset')
        if (x['pitch'] is None) != (y['pitch'] is None):
            changed.add('rest')
        if p != t or changed - fields:
            issues.append(dict(kind='edit_lock', event=eid, fields=sorted(changed - fields), part=p,
                               before=[pair(a), pair(b)], after=[pair(u), pair(v)]))
    spans = track(data)
    for i, (x, y) in enumerate(zip(edit['harmony'], harmony, strict=True)):
        span = spans[i]
        if x != y and not any('harmony' in allowed(p,q(span['start']),q(span['end'])) for p in data['names']):
            issues.append(dict(kind='edit_harmony', bar=i))
    return issues


def verify_plan(plan, score, harmony, *, performance=None):
    return _verify(plan.data, score, harmony, performance, {}, {})


def _instance_key(onset, notes):
    return onset, tuple((e['id'], e['pitch']['letter'], e['pitch']['alter'], e['pitch']['octave']) for e in notes)


def _verify(data, score, harmony, performance, cached, dependencies):
    c.validate_score(score)
    if any(not e.get('id') for line in score['voices'] for e in line):
        raise ValueError('missing event id')
    spans = track(data)
    if len(score['voices']) != len(data['names']) or len(harmony) != len(spans):
        raise ValueError('part or harmony count mismatch')
    spec = c.empty_spec(rules=parallel_rules(data))
    voices = [c._time_voice(v) for v in score['voices']]
    if 'windows' in cached:
        old, fresh = cached['windows'], {}
        base = c._verify_base(score, spec, None, False, old, fresh)
        reused = len(old.keys() & fresh.keys())
        dependencies.update(reused_windows=reused, recomputed_windows=len(fresh)-reused,
                            invalidated_windows=len(old)-reused)
        totals, issues, terms = base['voice_duration'], base['violations'], base['preference_costs']
    else:
        durations, issues, _ = c._verify_timeline(score, spec, voices)
        totals = [pair(t) for t in durations]
        terms = c.preference_cost(spec, score)
    issues.extend(edit_errors(data, score, harmony))
    chords = [tones(data,i,h) for i,h in enumerate(harmony)]
    lines = dict(zip(data['names'], voices, strict=True))
    frames = _windows(voices)
    dependencies.update(rechecked_rules=[], reused_rules=[], reused_instances=0, recomputed_instances=0)
    expected = boundary(data, data['bars'])
    if any(q(x) != expected for x in totals):
        issues.append(dict(kind='form_length', expected=pair(expected), actual=totals))
    boundaries = []
    for name, _ in data['sections']:
        bars = section_bars(data, name)
        pos = boundary(data, bars.start)
        boundaries.append(dict(section=name, start=pair(pos), end=pair(boundary(data, bars.stop)),
                               connections={p: [e['id'] for a, b, e in line if a <= pos <= b] for p, line in lines.items()}))
    allocation, derivation, harmony_rows, shared = [], [], [], []
    root_parts = [x['part'] for x in data['controls'] if x['kind'] == 'root']
    harmonic = set(harmony_parts(data))
    cursor = 0
    for i, symbol in enumerate(harmony):
        pos = q(spans[i]['start'])
        required = [v for x in data['controls'] if x['kind'] == 'harmony_at'
                    for b, v in zip(x['bars'], x['values']) if b == i]
        if symbol not in spans[i]['choices'] or any(symbol != v for v in required):
            issues.append(dict(kind='harmony_at', bar=i))
        while cursor<len(frames) and q(frames[cursor]['end'])<=pos:
            cursor += 1
        sounds = [note['key'] for note in frames[cursor]['active']
                  if data['names'][note['voice']] in harmonic] if cursor<len(frames) else []
        low = min(sounds, default=None)
        harmony_rows.append(dict(bar=i, symbol=symbol, expected=required, chord=chords[i], actual=sounds, bass=low,
                                 outside=[k for k in sounds if k % 12 not in chords[i]]))
        if root_parts and (low is None or low % 12 != chords[i][0]):
            issues.append(dict(kind='actual_bass', bar=i, bass=low))
        if 'track' in data:
            harmony_rows[-1].update(start=pair(pos), end=spans[i]['end'], analysis=analyze(spans[i]['key'],symbol))
            expected_bass = harmony_rows[-1]['analysis']['bass']
            end = q(spans[i]['end'])
            if data.get('lead_sheet'):
                harmony_rows[-1]['outside'] = [k for part in data['names'] if part in harmonic
                                               for a, b, e in lines[part] if a < end and pos < b
                                               and (k := midi(e)) is not None and k % 12 not in chords[i]]
            bass_windows = []
            for frame in frames[cursor:cursor + 1] if data.get('lead_sheet') else frames:
                start,stop = max(pos,q(frame['start'])),min(end,q(frame['end']))
                if start>=stop:
                    continue
                low = min((e['key'] for e in frame['active'] if data['names'][e['voice']] in harmonic),default=None)
                bass_windows.append(dict(start=pair(start),end=pair(stop),bass=low,expected=expected_bass,
                                         valid=low is not None and low%12==expected_bass))
            harmony_rows[-1]['bass_windows'] = bass_windows
    timeline = {p: [(a,b,'p:'+e['id'] if midi(e) is not None else None) for a,b,e in line] for p,line in lines.items()}
    values = {'p:'+e['id']:midi(e) for line in lines.values() for _,_,e in line}
    values.update({f'h:{i}':h for i,h in enumerate(harmony)})
    checked = []
    if all(h in s['choices'] for s,h in zip(spans,harmony)):
        spelled_notes = {'p:'+e['id']:e['pitch'] for line in lines.values() for _,_,e in line}
        poly = counterpoint(data,timeline,lambda v,k,s: spelled_notes[v])
        for source in (harmony_constraints(data,timeline),structural(data,timeline),poly):
            for kind,names,test in source:
                valid = test(*(values[n] for n in names))
                checked.append(dict(kind=kind,variables=names,valid=valid))
                if not valid:
                    issues.append(checked[-1])
    for entry in data.get('phrases',[]):
        t,u = section_span(data,entry['section'])
        segment = [(a,b,e) for a,b,e in lines[entry['part']] if t<=a<u]
        matches = [row for row in phrase_rows(data,entry) if _matches(row,segment,chords,data,entry['grammar'])]
        if data['version'] >= 2 and not (segment and segment[0][0] == t and segment[-1][1] == u):
            matches = []
        derivation.append(dict(part=entry['part'],section=entry['section'],matches=matches,hard=True))
        if not matches:
            issues.append(dict(kind='phrase',part=entry['part'],section=entry['section']))
    for part, line in lines.items():
        lo, hi = data['parts'][part]
        controls = [x for x in data['controls'] if x.get('part') == part]
        sounding = [(a, e) for a, _, e in line if midi(e) is not None]
        for a, _, e in line:
            k = midi(e)
            allocation.append(dict(part=part, id=e['id'], key=k, bounds=[lo, hi]))
            if k is not None and not lo <= k <= hi:
                issues.append(dict(kind='range', event=e['id'], key=k))
            if k is not None and data.get('chorale') and e['pitch'] != spelled(harmony_rows[slot(data,a)]['analysis'],k):
                issues.append(dict(kind='spelling',event=e['id']))
        if line[-1][1] != expected and data['version'] == 1:
            continue
        if part in data['lines'] and not _material(data['lines'][part], line, chords, data):
            issues.append(dict(kind='material', part=part))
        for rule in controls:
            kind = rule['kind']
            if kind == 'final' and (not sounding or midi(sounding[-1][1]) % 12 != scale(local_key(data,sounding[-1][0]))[rule['degree'] - 1]):
                issues.append(dict(kind=kind, part=part))
            if kind == 'scale' and any(midi(e) % 12 not in scale(local_key(data,a)) for a,e in sounding):
                issues.append(dict(kind=kind, part=part))
            if kind == 'root' and any(midi(e) % 12 != chords[slot(data,a)][0] for a, e in sounding):
                issues.append(dict(kind=kind, part=part))
        if not (controls or part in data['rhythms'] or data.get('textures') or data['grammars']):
            continue
        cursor = 0
        previous_key = None
        for bar in range(data['bars']):
            start, stop = boundary(data, bar), boundary(data, bar + 1)
            chord = chords[slot(data,start)]
            begin = cursor
            previous = previous_key if data['version']>=2 else None
            while cursor<len(line) and line[cursor][0]<stop:
                event = line[cursor][2]
                if event['pitch'] is not None:
                    previous_key = midi(event)
                cursor += 1
            segment = line[begin:cursor]
            down = None
            if segment and segment[0][0]==start:
                down = midi(segment[0][2])
            elif begin and line[begin-1][1]>start:
                down = midi(line[begin-1][2])
            for rule in controls:
                if bar == 0 and data.get('pickup') and rule['kind'] == 'downbeat':
                    continue
                if rule['kind'] in ('root', 'downbeat') and (down is None or down % 12 not in (chord[:1] if rule['kind'] == 'root' else chord)):
                    issues.append(dict(kind=rule['kind'], part=part, bar=bar))
            if part in data['rhythms']:
                if (data['version'] >= 3 and (not segment or segment[0][0] != start or segment[-1][1] != stop)
                        or not any(_material(row, segment, chords, data, previous) for row in rhythm_options(data,part,bar))):
                    issues.append(dict(kind='rhythm', part=part, bar=bar))
            texture = arrangement(data,part,bar)
            exact_bar = bool(segment) and segment[0][0] == start and segment[-1][1] == stop
            if texture and texture['pattern'] and (data['version'] >= 2 and not exact_bar or
                                                   not _material(pattern(data,texture,bar),segment,chords,data)):
                issues.append(dict(kind='pattern',part=part,bar=bar))
            for entry, options in derivations(data, part, bar):
                matches = [r for r in options if _matches(r, segment, chords, data, entry['grammar'])]
                if data['version'] >= 2 and not exact_bar:
                    matches = []
                derivation.append(dict(part=part, bar=bar, hard=entry['hard'], matches=matches))
                if entry['hard'] and not matches:
                    issues.append(dict(kind='grammar', part=part, bar=bar))
    for link in data['shares']:
        def fragment(part, section):
            events = section_events(data, lines[part], section)
            if data['version'] == 1:
                return [e for _, _, e in events]
            return [dict(e, duration=pair(b-a)) for a, b, e in events]
        x = fragment(link['part'], link['source'])
        y = fragment(link['target_part'], link['target'])
        want_pitch = bool({'theme', 'pitch'} & set(link['fields']))
        want_time = bool({'theme', 'rhythm'} & set(link['fields']))
        src = [None if midi(e) is None else midi(e) + link['transpose'] for e in x]
        dst = [midi(e) for e in y]
        valid = (not want_pitch or src == dst) and (not want_time or shape(x) == shape(y))
        if data['version'] >= 2:
            valid = valid and bool(x) and len(x) == len(y)
        shared.append(dict(link=link, source=x, target=y, valid=valid))
        if not valid:
            issues.append(dict(kind='return', link=link))
    cfg = data['native']
    path = _native(cfg, lines[cfg['part']], issues) if cfg else []
    if 'performance' in data:
        from .ensemble import performance_times
        settings = data['performance']
        times = performance_times(data,lines)
        clock = [dict(id=e['id'],voice=i,start=pair(times[a]),stop=pair(times[b]),pitch=e['pitch'],
                      velocity=settings['velocity'].get(part,e.get('velocity',64)))
                 for i,(part,line) in enumerate(lines.items()) for a,b,e in line]
    else:
        clock = _performance_clock(voices, data['bpm'])
    if performance is not None and performance != clock:
        issues.append(dict(kind='performance'))
    if any(type(x['velocity']) != int or not 1 <= x['velocity'] <= 127 for x in clock):
        issues.append(dict(kind='velocity'))
    results = []
    for rule in formal_rules(data):
        rule_lines = {p: [(a, b, e if e['pitch'] is not None else None) for a, b, e in lines[p]]
                      for p in rule['parts']}
        checks = []
        previous = cached.get('instances', {}).get(rule['id'], {})
        reused = 0
        for onset, notes in instances(data, rule, rule_lines):
            key = _instance_key(onset, notes)
            if key in previous:
                reused += 1
                valid = previous[key]
            else:
                valid = accepts(rule, [e['pitch'] for e in notes])
            checks.append(dict(start=pair(onset), events=[e['id'] for e in notes], valid=valid))
        unchanged = reused == len(checks) == len(previous) and rule['id'] in cached.get('instances', {})
        dependencies['reused_rules' if unchanged else 'rechecked_rules'].append(rule['id'])
        dependencies['reused_instances'] += reused
        dependencies['recomputed_instances'] += len(checks) - reused
        hits = [row for row in checks if not row['valid']]
        cost = pair(q(rule.get('weight', 0)) * len(hits))
        results.append(dict(rule=rule, checks=checks, hits=len(hits), exact_cost=cost))
        if rule['severity'] == 'hard':
            issues.extend(dict(kind='formal_rule', rule=rule['id'], parts=rule['parts'], **hit) for hit in hits)
        else:
            terms.append(dict(preference_id=rule['id'], formal_rule=rule['kind'], unit='violation',
                              raw_cost=len(hits), weight=rule['weight'], exact_cost=cost))
    for pref in data['preferences']:
        keys = [midi(e) for _, _, e in lines[pref['part']] if midi(e) is not None]
        raw = sum(abs(y - x) for x, y in zip(keys, keys[1:]))
        terms.append(dict(preference_id='motion', part=pref['part'], unit='semitone', raw_cost=raw,
                          weight=pref['weight'], exact_cost=pair(q(pref['weight']) * raw)))
    parallels = c._parallel_windows(
        (frame['start'], {note['voice']: (note['index'], voices[note['voice']][note['index']][2]['pitch'])
                          for note in frame['active']}) for frame in frames)
    report = dict(version=1, plan_sha256=c.digest(data), score_sha256=c.digest(score), status='failed' if issues else 'passed',
                violations=issues, terms=terms, exact_cost=pair(c._cost(terms)), form=boundaries, totals=totals,
                windows=frames, parallels=parallels, harmony=harmony_rows, returns=shared,
                grammar=derivation, allocation=allocation, native=path, performance=clock,
                coverage=dict(program='whole_score', lean='pending', unverified=['listening', 'four_voice_cadence']))
    if any(rule['kind'] == 'part_downbeat' for rule in data['controls']):
        onsets = {p: {a: e for a, _, e in lines[p]} for p in data['part_meters']}
        report['part_downbeats'] = []
        for name, part, bar, t in part_downbeats(data):
            event = onsets[part].get(t)
            key = midi(event) if event else None
            i = slot(data, t)
            valid = key is not None and key % 12 in chords[i]
            report['part_downbeats'].append(dict(id=name, part=part, bar=bar, start=pair(t), slot=i,
                                                 event=event['id'] if event else None, key=key, valid=valid))
            if not valid:
                issues.append(dict(kind='part_downbeat', part=part, bar=bar, start=pair(t), slot=i))
        report['status'] = 'failed' if issues else 'passed'
    if 'section_cadences' in data:
        from .generator_structure import check_section_cadences
        checks = check_section_cadences(data, frames, harmony_rows)
        report['section_cadences'] = checks
        issues.extend(item for item in checks if not item['valid'])
        report['status'] = 'failed' if issues else 'passed'
    if 'performance' in data:
        report['cues'] = [dict(beat=t,seconds=pair(times[q(t)])) for t in settings['cues']]
        if 'sustain' in settings:
            report['sustain'] = {player: [[pair(times[q(a)]), pair(times[q(b)])] for a, b in spans]
                                 for player, spans in settings['sustain'].items()}
    if 'media' in data:
        from .ensemble import performance_times
        cfg = data['media']
        times = performance_times(data,lines)
        marks,edges,route = [],[],[]
        for cue in cfg['cues']:
            t = q(cue['beat'])
            frame = times[t]*q(cfg['fps'])
            error = abs(frame-cue['frame'])
            attack = next((e['id'] for a,_,e in lines[cue['part']] if a==t and midi(e) is not None),None)
            marks.append(dict(cue,actual=pair(frame),error=pair(error),event=attack,
                              valid=attack is not None and error<=q(cue['tolerance'])))
        for left,right in cfg['edges']:
            end,start = section_span(data,left)[1],section_span(data,right)[0]
            pairs = []
            for part,line in lines.items():
                x = next((e for _,b,e in line if b==end),None)
                y = next((e for a,_,e in line if a==start),None)
                valid = x is not None and y is not None and midi(x)==midi(y)
                pairs.append(dict(part=part,left=x and x['id'],right=y and y['id'],valid=valid))
            edges.append(dict(source=left,target=right,end=pair(end),start=pair(start),voices=pairs,
                              valid=all(p['valid'] for p in pairs)))
        cursor_time = q(0)
        for name in cfg['path']:
            a,b = section_span(data,name)
            duration = times[b]-times[a]
            route.append(dict(section=name,start=pair(cursor_time),duration=pair(duration)))
            cursor_time += duration
        report['media'] = dict(cues=marks,edges=edges,path=route,duration=pair(cursor_time))
        if any(not item['valid'] for item in [*marks,*edges]):
            report['status'] = 'failed'
            issues.append(dict(kind='media_boundary'))
    if data.get('priorities'):
        report['objective'] = [pair(sum(q(term['exact_cost']) for term in terms if term['preference_id'] in group))
                               for group in data['priorities']]
    if data.get('lyrics'):
        report['lyrics'] = {}
        report['coverage']['unverified'].append('lyric_text_lean')
        for part, entries in data['lyrics'].items():
            attacks = {a: e for a, _, e in lines[part] if e['pitch'] is not None}
            alignment = []
            for entry in entries:
                note = attacks.get(q(entry['onset']), {})
                source = note.get('source')
                actual = source.get('syllable') if isinstance(source, dict) else None
                alignment.append(dict(entry, event=note.get('id'), actual=actual, valid=actual == entry['text']))
                if actual != entry['text']:
                    issues.append(dict(kind='syllable', part=part, **alignment[-1]))
            report['lyrics'][part] = alignment
        report['status'] = 'failed' if issues else 'passed'
    if data.get('bindings'):
        report['bindings'] = {part:{k:v for k,v in entry.items() if k!='source'}
                              for part,entry in data['bindings'].items()}
    if data.get('groups'):
        report['groups'] = [dict(path=g['path'], span=list(map(pair, section_span(data,g['path']))))
                            for g in data['groups']]
    if data.get('layers'):
        report['layers'] = []
        for entry in data['layers']:
            a,b = section_span(data,entry['section'])
            for frame in frames:
                start,stop = max(a,q(frame['start'])),min(b,q(frame['end']))
                if start < stop:
                    report['layers'].append(dict(entry,start=pair(start),end=pair(stop),count=len(frame['active'])))
    if data.get('densities'):
        report['densities'] = [dict(entry, attacks=sum(1 for a,_,e in lines[entry['part']]
                                                       if e['pitch'] is not None and start<=a<stop))
                               for entry in data['densities'] for start,stop in [section_span(data,entry['section'])]]
    if results:
        report['formal_rules'] = results
    if 'track' in data or checked:
        report['part_writing'] = checked
    if 'orchestra' in data or 'ensemble' in data:
        report['instruments'] = instruments(data)
    if 'ensemble' in data:
        from .ensemble import instrument_changes, performance_times, workloads, written_notes
        report['players'] = written_notes(data, lines, issues)
        times = performance_times(data, timeline)
        if any('change_ms' in cfg for cfg in data['ensemble'].values()):
            report['instrument_changes'] = list(instrument_changes(data, timeline, times))
        if 'workloads' in data:
            report['workloads'] = workloads(data, timeline, times)
        if data.get('media', {}).get('check_players'):
            from .ensemble import path_playability
            report['media']['players'] = path_playability(data, timeline, times)
            issues.extend(dict(row, kind=row['kind'] + ':' + row['player'])
                          for row in report['media']['players'] if not row['valid'])
        if 'fingerings' in data:
            from .string_fingering import check_fingerings
            report['fingerings'] = check_fingerings(data, lines)
            if any(item['status'] != 'feasible' for item in report['fingerings'].values()):
                report['coverage']['unverified'].append('string_fingering_lean')
            for player, result in report['fingerings'].items():
                if result['status'] != 'feasible':
                    issues.append(dict(kind='fingering', player=player, status=result['status'],
                                       conflict=result.get('conflict')))
        report['status'] = 'failed' if issues else 'passed'
    if data.get('chorale'):
        report['coverage']['unverified'].remove('four_voice_cadence')
    if data.get('figured'):
        report['coverage']['unverified'].append('figured_chorale_lean')
    return report


class RevisionChecker:
    def __init__(self, plan):
        self.data = data = plan.data
        edit = data['edit']
        if not edit:
            raise ValueError('select a parent before incremental verification')
        self.cached = dict(windows={}, instances={})
        c._verify_base(edit['score'], c.empty_spec(rules=parallel_rules(data)), None, False, {}, self.cached['windows'])
        timeline = {p: [(a,b,e if e['pitch'] is not None else None) for a,b,e in c._time_voice(line)]
                    for p,line in zip(data['names'], edit['score']['voices'], strict=True)}
        for rule in formal_rules(data):
            if rule not in edit.get('rules', []):
                continue
            self.cached['instances'][rule['id']] = {
                _instance_key(onset, notes): accepts(rule, [e['pitch'] for e in notes])
                for onset,notes in instances(data,rule,timeline)}
        self.events = self._index(edit['score'])

    def _index(self, score):
        return {e['id']: (p,a,b,e) for p,line in zip(self.data['names'],score['voices'],strict=True)
                for a,b,e in c._time_voice(line)}

    def check(self, score, harmony):
        begin = perf_counter()
        data = self.data
        edit = data['edit']
        if len(harmony)!=len(track(data)) or len(score['voices'])!=len(data['names']):
            raise ValueError('part or harmony count mismatch')
        current = self._index(score)
        changed = sorted(k for k in current.keys() | self.events.keys() if current.get(k) != self.events.get(k))
        spans = [index[k][:3] for index in (self.events,current) for k in changed if k in index]
        slots = [i for i,row in enumerate(track(data)) if harmony[i] != edit['harmony'][i] or any(
            a < q(row['end']) and q(row['start']) < b for _,a,b in spans)]
        areas = [name for name,_ in data['sections']] + [g['path'] for g in data.get('groups', [])]
        for i,row in enumerate(track(data)):
            if harmony[i] != edit['harmony'][i]:
                spans.extend((p,q(row['start']),q(row['end'])) for p in data['names'])
        links = []
        for link in data['shares']:
            source = (link['part'],*section_span(data,link['source']))
            target = (link['target_part'],*section_span(data,link['target']))
            links.extend([(source,target),(target,source)])
        for link in data.get('motives',[]):
            a,b,t = map(q,(link['start'],link['end'],link['at']))
            source = (link['part'],a,b)
            target = (link['target'],t,t+(b-a)*q(link['stretch']))
            links.extend([(source,target),(target,source)])
        for left,right in data.get('media',{}).get('edges',[]):
            end,start = section_span(data,left)[1],section_span(data,right)[0]
            for index in (self.events,current):
                before = {p:(p,a,b) for p,a,b,_ in index.values() if a<end<=b}
                after = {p:(p,a,b) for p,a,b,_ in index.values() if a<=start<b}
                for p in before.keys() & after.keys():
                    links.extend([(before[p],after[p]),(after[p],before[p])])
        for player in data.get('fingerings', {}).keys() | data.get('workloads', {}).keys():
            parts = [(p, q(0), boundary(data, data['bars'])) for p, cfg in data['ensemble'].items()
                     if cfg['player'] == player]
            links.extend((p, other) for p in parts for other in parts)
        pending = set(spans)
        reached = set()
        while pending:
            part,start,stop = pending.pop()
            reached.add((part,start,stop))
            for (name,a,b),target in links:
                if name==part and a<stop and start<b and target not in reached:
                    pending.add(target)
        affected = {(p,name) for name in areas for t,u in [section_span(data,name)]
                    for p,a,b in reached if a < u and t < b}
        dependencies = dict(parent=edit['parent'], changed_events=changed, harmony_slots=slots,
                            affected_sections=[list(x) for x in sorted(affected)],
                            changed_rules=[r['id'] for r in data['rules'] if r not in edit.get('rules', [])],
                            recomputed='structure, controls, harmony, transitions and global preferences')
        report = _verify(data, score, harmony, None, self.cached, dependencies)
        return dict(report=report, dependencies=dependencies, elapsed=perf_counter()-begin)


def recheck(plan, score, harmony):
    return RevisionChecker(plan).check(score, harmony)
