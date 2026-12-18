from collections import defaultdict
from itertools import product
from time import perf_counter

from . import composer as c
from .generator_harmony import tones, track
from .generator_plan import Note, Relative, Rest, boundary, pair, q


def _model(family, program, low, high, shift, capacity, span, breath, techniques):
    return dict(family=family, program=program, range=[low, high], written_shift=shift,
                polyphony=capacity, hand_span=span, breath_seconds=breath,
                techniques=['ordinary', *techniques], dynamics=[1,127],
                unmodeled=['fingering', 'instrument_change_time', 'fatigue'])


_MODELS = {
    'violin': _model('strings',40,55,96,0,1,None,None,['pizzicato','mute']),
    'viola': _model('strings',41,48,84,0,1,None,None,['pizzicato','mute']),
    'cello': _model('strings',42,36,76,0,1,None,None,['pizzicato','mute']),
    'flute': _model('woodwind',73,60,93,0,1,None,12,['flutter']),
    'clarinet_bb': _model('woodwind',71,50,89,2,1,None,12,[]),
    'horn_f': _model('brass',60,34,77,7,1,None,10,['mute']),
    'trumpet_bb': _model('brass',56,52,82,2,1,None,10,['mute']),
    'piano': _model('keyboard',0,21,108,0,10,12,None,['pedal']),
    'guitar': _model('guitar',24,40,83,12,6,None,None,['mute']),
    'bass': _model('bass',33,28,67,12,1,None,None,['mute']),
    'drums': _model('percussion',0,35,81,0,4,None,None,[]),
}


def ensemble(data, assignments, registry):
    if set(assignments) != set(data['names']) or 'orchestra' in data:
        raise ValueError('one assignment per part required, incompatible with orchestrate')
    models = {**_MODELS, **registry}
    rows = {}
    for part, entry in assignments.items():
        item = dict(instrument=entry) if isinstance(entry, str) else dict(entry)
        name = item.pop('instrument')
        if name not in models:
            raise ValueError('unknown instrument: ' + name)
        rows[part] = dict(instrument=name, model=models[name], player=item.pop('player',part),
                          hand=item.pop('hand',None), technique=item.pop('technique','ordinary'))
        if 'change_ms' in item:
            rows[part]['change_ms'] = item.pop('change_ms')
        if item:
            raise ValueError('unknown assignment fields: ' + str(sorted(item)))
    return rows


def assign_players(plan, choices, *, registry=None, seed=0, max_assignments=128, max_nodes=50000, timeout_ms=None):
    from .generator import solve
    names = plan.data['names']
    if set(choices)!=set(names) or any(not isinstance(row,(list,tuple)) or not row for row in choices.values()):
        raise ValueError('one nonempty list of player assignments per part required')
    if any(type(n)!=int or n<1 for n in (max_assignments,max_nodes)) or (
            timeout_ms is not None and (type(timeout_ms)!=int or timeout_ms<1)):
        raise ValueError('positive assignment and search budgets required')
    started = perf_counter()
    report = dict(seed=seed,max_assignments=max_assignments,max_nodes=max_nodes,timeout_ms=timeout_ms,
                  attempts=[],nodes=0,status='budget_exhausted')
    for row in product(*(choices[p] for p in names)):
        remaining = None if timeout_ms is None else timeout_ms-int((perf_counter()-started)*1000)
        if len(report['attempts'])>=max_assignments or report['nodes']>=max_nodes or remaining is not None and remaining<=0:
            return None,report
        assignment = dict(zip(names,row,strict=True))
        candidate = plan.ensemble(assignment,registry=registry)
        result = solve(candidate,seed=seed,max_solutions=1,max_nodes=max_nodes-report['nodes'],timeout_ms=remaining)
        record = result.record
        report['nodes'] += record['nodes']
        report['attempts'].append(dict(assignment=assignment,nodes=record['nodes'],stop=record['stop'],
                                       status='feasible' if result.feasible else record['status'],
                                       rules=sorted({entry['rule'] for entry in record['deletions']})))
        if result.feasible:
            report.update(status='feasible',assignment=assignment)
            return result,report
        if record['status']=='budget_exhausted':
            return None,report
    report['status'] = 'infeasible_in_domain'
    return None,report


def validate_ensemble(data):
    rows = data['ensemble']
    if set(rows) != set(data['names']) or 'orchestra' in data:
        raise ValueError('inconsistent ensemble')
    models = {}
    delays = {}
    for entry in rows.values():
        m, name, hand = entry['model'], entry['instrument'], entry['hand']
        if (set(m) != set(_MODELS['violin']) or not isinstance(name,str) or not name
                or models.setdefault(name,m) != m or not isinstance(entry['player'],str) or not entry['player']
                or not isinstance(m['family'],str) or not m['family'] or not isinstance(m['unmodeled'],list)
                or not isinstance(m['techniques'],list) or entry['technique'] not in m['techniques']
                or (hand not in ('left','right') if m['hand_span'] is not None else hand is not None)):
            raise ValueError('invalid player, hand, instrument or technique')
        if 'change_ms' in entry:
            delay = entry['change_ms']
            if (data['version']<2 or data.get('window_proof')!=1 or type(delay)!=int or delay<0
                    or delays.setdefault(entry['player'],delay)!=delay):
                raise ValueError('expected one nonnegative change_ms per player')
        lo, hi = m['range']
        v, w = m['dynamics']
        shift = m['written_shift']
        if (any(type(x) != int for x in (lo,hi,v,w,shift,m['polyphony'],m['program']))
                or not 0 <= lo <= hi <= 127 or not 0 <= lo+shift <= hi+shift <= 127
                or not 1 <= v <= w <= 127 or m['polyphony'] < 1 or not 0 <= m['program'] <= 127
                or any(x is not None and (type(x) != int or x < 1) for x in (m['hand_span'],m['breath_seconds']))):
            raise ValueError('invalid instrument limits')


def parts(data):
    return [dict(name=entry['instrument'], player=entry['player'], hand=entry['hand'],
                 technique=entry['technique'], drums=entry['model']['family']=='percussion', **entry['model'])
            for p in data['names'] for entry in [data['ensemble'][p]]]


def validate_performance(data):
    cfg = data['performance']
    end = boundary(data,data['bars'])
    if (type(cfg['seed'])!=int or type(cfg['jitter_ms'])!=int or cfg['jitter_ms']<0
            or any(p not in data['names'] or type(v)!=int or not 1<=v<=127 for p,v in cfg['velocity'].items())
            or any(not 0<=q(t)<=end for t in cfg['cues'])):
        raise ValueError('invalid performance seed, jitter, velocity or cue')
    previous = q(0)
    for time,bpm in cfg['tempi']:
        if type(bpm)!=int or bpm<=0 or not previous<q(time)<end:
            raise ValueError('expected increasing tempo change positions inside score')
        previous = q(time)


def performance_times(data, lines):
    cfg = data.get('performance',{})
    changes = {q(t):bpm for t,bpm in cfg.get('tempi',[])}
    fixed = {q(0),boundary(data,data['bars']),*changes,*map(q,cfg.get('cues',[]))}
    if 'media' in data:
        from .generator_structure import section_span
        fixed.update(q(mark['beat']) for mark in data['media']['cues'])
        for edge in data['media']['edges']:
            for section in edge:
                fixed.update(section_span(data,section))
    points = sorted(fixed | {t for line in lines.values() for a,b,_ in line for t in (a,b)})
    seconds = [q(0)]
    bpm = data['bpm']
    for a,b in zip(points,points[1:]):
        bpm = changes.get(a,bpm)
        seconds.append(seconds[-1]+(b-a)*60/bpm)
    result = dict(zip(points,seconds))
    bound = cfg.get('jitter_ms',0)
    for i,t in enumerate(points):
        if t in fixed or not bound:
            continue
        sample = int(c.digest([cfg['seed'],pair(t)])[:16],16)%(2*bound+1)-bound
        limit = min(seconds[i]-seconds[i-1],seconds[i+1]-seconds[i])/3
        result[t] += max(-limit,min(limit,q(sample)/1000))
    return result


def instrument_changes(data, lines):
    delays = {cfg['player']:cfg['change_ms'] for cfg in data['ensemble'].values() if 'change_ms' in cfg}
    if not delays:
        return
    times = performance_times(data,lines)
    grouped = defaultdict(list)
    for part,cfg in data['ensemble'].items():
        if cfg['player'] in delays:
            grouped[cfg['player']].extend((a,b,cfg['instrument'],part) for a,b,x in lines[part] if x)
    for player,events in grouped.items():
        previous = None
        for a,b,name,part in sorted(events):
            if previous is not None and previous[1]!=name:
                end,old,source = previous
                gap = (times[a]-times[end])*1000
                yield dict(player=player,from_part=source,to_part=part,from_instrument=old,to_instrument=name,
                           stop=pair(end),start=pair(a),available_ms=pair(gap),required_ms=delays[player],
                           valid=gap>=delays[player])
            if previous is None or b>previous[0]:
                previous = b,name,part


def workloads(data, lines):
    limits = data.get('workloads')
    if not limits:
        return {}
    times = performance_times(data, lines)
    grouped = defaultdict(list)
    for part, cfg in data['ensemble'].items():
        player = cfg['player']
        if player in limits:
            grouped[player].extend((times[a]*1000, times[b]*1000) for a, b, x in lines[part] if x)
    result = {}
    for player, limit in limits.items():
        spans = []
        for a, b in sorted(grouped[player]):
            if spans and a <= spans[-1][1]:
                spans[-1] = spans[-1][0], max(spans[-1][1], b)
            else:
                spans.append((a, b))
        first = 0
        total = peak = start = stop = q(0)
        # Between successive stops, the occupied duration can only decrease during gaps and increase during playing.
        for a, b in spans:
            total += b-a
            left = max(q(0), b-limit['window_ms'])
            while spans[first][1] <= left:
                total -= spans[first][1]-spans[first][0]
                first += 1
            active = total - max(q(0), left-spans[first][0])
            if active > peak:
                peak, start, stop = active, left, b
        result[player] = dict(start_ms=pair(start), stop_ms=pair(stop), active_ms=pair(peak),
                              valid=peak <= limit['max_active_ms'], **limit)
    return result


def constraints(data, lines):
    for player, load in workloads(data, lines).items():
        yield 'workload:'+player, [], lambda ok=load['valid']: ok
    for change in instrument_changes(data,lines):
        yield 'instrument_change:'+change['player'], [], lambda ok=change['valid']: ok
    times = performance_times(data,lines) if 'performance' in data else None
    grouped = defaultdict(list)
    for part, cfg in data['ensemble'].items():
        model = cfg['model']
        lo, hi = model['range']
        active = [(a,b,x) for a,b,x in lines[part] if x]
        yield 'player_active:'+part, [], lambda ok=bool(active): ok
        for a,b,x in active:
            yield 'player_range:'+part, [x], lambda k,l=lo,h=hi: l <= k <= h
            grouped[cfg['player']].append((a,b,x,cfg))
    for player, row in grouped.items():
        held = []
        start = previous_end = previous_name = None
        for a,b,x,cfg in sorted(row, key=lambda e: e[:3]):
            held = [e for e in held if e[0] > a]
            model, name, hand = cfg['model'], cfg['instrument'], cfg['hand']
            if any(e[2]['instrument'] != name for e in held):
                yield 'player_conflict:'+player, [], lambda: False
            held.append((b,x,cfg))
            yield 'polyphony:'+player, [], lambda ok=len(held)<=model['polyphony']: ok
            if model['hand_span'] is not None:
                same = [y for _,y,c in held if c['hand']==hand]
                yield 'hand_capacity:'+player, [], lambda ok=len(same)<=5: ok
                for y in same[:-1]:
                    yield 'hand_span:'+player, [y,x], lambda u,v,s=model['hand_span']: abs(u-v)<=s
            if name != previous_name or a > previous_end:
                start,previous_end = a,b
            previous_end,previous_name = max(previous_end,b),name
            if model['breath_seconds'] is not None:
                elapsed = times[b]-times[start] if times is not None else (b-start)*60/data['bpm']
                ok = elapsed <= model['breath_seconds']
                yield 'breath:'+player, [], lambda valid=ok: valid


def written_notes(data, lines, issues):
    notes = []
    for part, cfg in data['ensemble'].items():
        m = cfg['model']
        lo, hi = m['dynamics']
        for a,b,e in lines[part]:
            if e['pitch'] is None:
                continue
            k = c._midi_pitch(e['pitch'])
            velocity = data.get('performance',{}).get('velocity',{}).get(part,e.get('velocity',64))
            if type(velocity)!=int or not lo <= velocity <= hi:
                issues.append(dict(kind='dynamic_range', part=part, event=e['id'], velocity=velocity))
            notes.append(dict(part=part, player=cfg['player'], event=e['id'], start=pair(a), end=pair(b),
                              concert=k, written=k+m['written_shift'], velocity=velocity))
    return notes


def accompany(plan, voices, style, pattern):
    data = plan.data
    if isinstance(voices,str):
        voices = [voices]
    presets = dict(chord=[1], broken=[1,3,2,3], pedal=[1], pedal_bass=[1], rhythm=[1,0,1,1], bass=[1,3], drums=[36,42,38,42])
    if style not in presets or not voices or len(set(voices)) != len(voices):
        raise ValueError('invalid accompaniment style or voices')
    order = presets[style] if pattern is None else list(pattern)
    if style in ('pedal','pedal_bass') and order != [1]:
        raise ValueError('pedal sustains the first root')
    chord_width = min(len(tones(data,i,s)) for i,row in enumerate(track(data)) for s in row['choices'])
    if not order or any(type(i)!=int or (i and not (35<=i<=81 if style=='drums' else 1<=i<=chord_width)) for i in order):
        raise ValueError('invalid accompaniment pattern')
    if style != 'chord' and len(voices)!=1:
        raise ValueError('one voice per pattern required')
    if style == 'chord' and any(n and n+len(voices)-1 > chord_width for n in order):
        raise ValueError('accompaniment exceeds available chord width')
    for i,part in enumerate(voices):
        events = []
        if style in ('pedal','pedal_bass'):
            plan = plan.line(part,[Note(Relative('chord',1),boundary(data,data['bars']))])
            return plan._update(pedal_bass=part) if style == 'pedal_bass' else plan
        for span in track(data):
            duration = (q(span['end']) - q(span['start'])) / len(order)
            for n in order:
                if not n:
                    events.append(Rest(duration))
                elif style == 'drums':
                    events.append(Note(n,duration))
                else:
                    events.append(Note(Relative('chord',n+i),duration))
        plan = plan.drum_line(part,events) if style == 'drums' else plan.line(part,events)
    return plan
