from itertools import combinations

from typing import Any, Iterable

from .generator_harmony import bass_pc, cadence_ok, harmony_parts, local_key, slot, suspension_steps, track
from .generator_plan import (Grammar, Note, Relative, Rest, bar_at, bar_size, beat_at, boundary,
                             event_data, q, scale, section_bars)


DESKS = {'violin': (40,55,96), 'viola': (41,48,84), 'cello': (42,36,76), 'flute': (73,60,93)}


def instruments(data):
    if 'ensemble' in data:
        from .ensemble import parts
        return parts(data)
    return [dict(name=d['desk'],program=DESKS[d['desk']][0],range=list(DESKS[d['desk']][1:]))
            for p in data['names'] for d in [data['orchestra'][p]]]


def section_span(data, section):
    bars = section_bars(data,section)
    return boundary(data, bars.start), boundary(data, bars.stop)


def diverse_candidates(result, *, limit, parts=None, beats=None, min_changes=1):
    from .composer import _time_voice
    if type(limit) is not int or limit < 1 or type(min_changes) is not int or min_changes < 1:
        raise ValueError('expected positive integer limit and min_changes')
    data = result.plan.data
    names = data['names']
    if parts is None:
        parts = names
    if (not isinstance(parts, (list, tuple)) or not parts or any(p not in names for p in parts)
            or len(parts) != len(set(parts))):
        raise ValueError('expected distinct named parts')
    indices = [names.index(p) for p in parts]
    end = boundary(data, data['bars'])
    start, stop = (q(0), end) if beats is None else map(q, beats)
    if not 0 <= start < stop <= end:
        raise ValueError('invalid candidate window')

    def events(candidate):
        return {(i, a): (b, e['pitch']) for i in indices
                for a, b, e in _time_voice(candidate.score['voices'][i]) if a < stop and start < b}

    ordered = sorted(result.candidates, key=lambda row: row.objective)
    if not ordered or limit == 1:
        return ordered[:limit]
    selected = [ordered[0]]
    selected_lines = [events(ordered[0])]
    remaining = [(row, events(row)) for row in ordered[1:]]
    while remaining and len(selected) < limit:
        eligible = []
        for row, line in remaining:
            distance = min(sum(old.get(k) != line.get(k) for k in old.keys() | line.keys())
                           for old in selected_lines)
            if distance >= min_changes:
                eligible.append((row, line, distance))
        if not eligible:
            break
        best = max(range(len(eligible)), key=lambda i: eligible[i][2])
        chosen, chosen_line, _ = eligible[best]
        selected.append(chosen)
        selected_lines.append(chosen_line)
        remaining = [(row, line) for row, line in remaining if row is not chosen]
    return selected


def check_section_cadences(data, frames, harmony_rows):
    part = harmony_parts(data)[0]
    voice = data['names'].index(part)
    endings = {q(row['end']): i for i, row in enumerate(harmony_rows)}
    checks = []
    for section, form in data['section_cadences'].items():
        start, end = section_span(data, section)
        i = endings[end]
        a, b = harmony_rows[i-1:i+1]
        t = q(b['start'])
        note = next((event for frame in frames if q(frame['start']) <= t < q(frame['end'])
                     for event in frame['active'] if event['voice'] == voice), None)
        pitch = note['key'] if note else None
        supported = all(row['symbol'] in data['track'][j]['choices'] and not row['outside']
                        and row['bass_windows'] and all(w['valid'] for w in row['bass_windows'])
                        for j, row in ((i-1, a), (i, b)))
        valid = (start <= q(a['start']) and supported and pitch is not None
                 and cadence_ok(form, a['analysis'], b['analysis'], pitch))
        checks.append(dict(kind='section_cadence', section=section, form=form, slots=[i-1, i],
                           symbols=[a['symbol'], b['symbol']], bass=[a['bass'], b['bass']],
                           arrival=b['start'], end=b['end'], part=part, event=note and note['id'],
                           pitch=pitch, valid=valid))
    return checks


def phrase_rows(data, entry):
    part, section = entry['part'], entry['section']
    bar = section_bars(data,section).start
    key = local_key(data, boundary(data, bar))
    return Grammar(**entry['grammar']).expand(context=dict(part=part,section=section,bar=bar,key=key))


def arrangement(data, part, bar):
    for entry in data.get('textures',[]):
        if entry['part'] == part and bar in section_bars(data,entry['section']):
            return entry


def pattern(data, entry, bar):
    length = bar_size(data, bar)
    if entry['role'] == 'silent':
        return [event_data(Rest(length))]
    order = entry['pattern']
    duration = length / len(order)
    return [event_data(Note(Relative('chord',n),duration) if n else Rest(duration)) for n in order]


def fragment(line, start, stop):
    return [(a-start,b-start,x) for a,b,x in line if start <= a < stop]


def section_events(data, line, section):
    start, stop = section_span(data, section)
    if data['version'] == 1:
        return fragment(line, start, stop)
    return [(max(a, start) - start, min(b, stop) - start, x)
            for a, b, x in line if a < stop and start < b]


def valid_window(xs, duration):
    return bool(xs) and xs[0][0] == 0 and xs[-1][1] == duration


def validate_media(data):
    cfg = data['media']
    if data['version']<2 or data.get('window_proof')!=1 or q(cfg['fps'])<=0 or not (cfg['cues'] or cfg['edges']):
        raise ValueError('expected positive fps and media cues or transitions')
    for cue in cfg['cues']:
        if (cue['part'] not in data['names'] or not 0<=q(cue['beat'])<boundary(data,data['bars'])
                or type(cue['frame'])!=int or cue['frame']<0 or q(cue['tolerance'])<0):
            raise ValueError('invalid frame cue')
    edges = set()
    for left,right in cfg['edges']:
        if not all(isinstance(name,str) and name for name in (left,right)) or (left,right) in edges:
            raise ValueError('invalid or duplicate transition')
        section_span(data,left)
        section_span(data,right)
        edges.add((left,right))
    path = cfg['path']
    if 'check_players' in cfg and (cfg['check_players'] is not True or not path or 'ensemble' not in data):
        raise ValueError('player checks require an ensemble and a media path')
    if path and (len(path)<2 or any(edge not in edges for edge in zip(path,path[1:]))):
        raise ValueError('path uses an undeclared transition')


def media_constraints(data, lines):
    from .ensemble import performance_times
    cfg = data['media']
    times = performance_times(data,lines)
    for i,cue in enumerate(cfg['cues']):
        beat = q(cue['beat'])
        attack = any(a==beat and x for a,_,x in lines[cue['part']])
        ok = attack and abs(times[beat]*q(cfg['fps'])-cue['frame'])<=q(cue['tolerance'])
        yield f'frame_{i}',[],lambda ok=ok: ok
    for i,(left,right) in enumerate(cfg['edges']):
        end,start = section_span(data,left)[1],section_span(data,right)[0]
        for line in lines.values():
            before = [x for _,b,x in line if b==end]
            after = [x for a,_,x in line if a==start]
            if not before or not after or bool(before[0])!=bool(after[0]):
                yield f'transition_{i}',[],lambda: False
            elif before[0] and before[0]!=after[0]:
                yield f'transition_{i}',[before[0],after[0]],lambda x,y: x==y


def _species_boundary(x, y):
    return x - y in (-12, 0, 7, 12)


def _species_perfect(x, y):
    return abs(x - y) in (0, 7, 12)


def _species_direct(p, q, r, s):
    return not _species_perfect(r, s) or (r - p) * (s - q) <= 0


def first_species_rows(cantus, domains, *, motion, max_perfect, max_nodes=50000, max_solutions=1):
    from .generator_rules import species_rules

    if (not isinstance(cantus, (list, tuple)) or len(cantus) < 2
            or any(type(k) is not int or not 0 <= k <= 127 for k in cantus)
            or not isinstance(domains, (list, tuple)) or len(domains) != len(cantus)):
        raise ValueError('expected a fixed cantus and one pitch domain per note')
    if (not isinstance(motion, (list, tuple)) or len(motion) != 2
            or any(type(k) is not int for k in motion) or not 0 <= motion[0] <= motion[1]
            or type(max_perfect) is not int or max_perfect < 0):
        raise ValueError('invalid first species configuration')
    if (type(max_nodes) is not int or max_nodes < 0 or max_solutions is not None
            and (type(max_solutions) is not int or max_solutions < 1)):
        raise ValueError('invalid search budget')
    vertical, melodic = species_rules('cp', 'cf')
    gaps, moves = set(vertical['allowed']), set(melodic['allowed'])
    last = len(cantus) - 1
    choices = []
    for i, (fixed, domain) in enumerate(zip(cantus, domains)):
        if (not isinstance(domain, (tuple, list, range)) or not domain
                or any(type(k) is not int or not 0 <= k <= 127 for k in domain)):
            raise ValueError('expected nonempty MIDI pitch domains')
        choices.append(sorted({k for k in domain if k - fixed in gaps
                               and (0 < i < last or _species_boundary(k, fixed))}, reverse=True))
    lo, hi = motion
    max_move = max(moves)
    rows = []
    stack = [([], 0, 0)]
    nodes = 0
    while stack:
        if max_solutions is not None and len(rows) >= max_solutions:
            stop = 'max_solutions'
            break
        if nodes >= max_nodes:
            stop = 'max_nodes'
            break
        row, distance, perfect = stack.pop()
        nodes += 1
        i = len(row)
        if i == len(cantus):
            rows.append(row)
            continue
        for k in choices[i]:
            step = k - row[-1] if row else 0
            if row and (step not in moves or not _species_direct(row[-1], cantus[i-1], k, cantus[i])):
                continue
            total = distance + abs(step)
            count = perfect + _species_perfect(k, cantus[i])
            if total <= hi and total + (last - i) * max_move >= lo and count <= max_perfect:
                stack.append((row + [k], total, count))
    else:
        stop = 'exhausted'
    return dict(rows=rows, nodes=nodes, stop=stop, complete=not stack)


def first_species(cfg, lines):
    part, cantus = lines[cfg['part']], lines[cfg['cantus']]
    if (len(part)<2 or len(part)!=len(cantus)
            or any((a,b)!=(t,u) or not x or not y for (a,b,x),(t,u,y) in zip(part,cantus))):
        yield 'species_alignment', [], lambda: False
        return
    pairs = [(x,y) for (_,_,x),(_,_,y) in zip(part,cantus)]
    for edge in (pairs[0],pairs[-1]):
        yield 'species_boundary', list(edge), _species_boundary
    for (a,b),(x,y) in zip(pairs,pairs[1:]):
        yield 'species_direct', [a,b,x,y], _species_direct
    lo,hi = cfg['motion']
    yield 'species_motion', [x for x,_ in pairs], lambda *xs: lo<=sum(abs(a-b) for a,b in zip(xs,xs[1:]))<=hi
    yield 'species_perfect', [k for pair in pairs for k in pair], lambda *xs: sum(
        _species_perfect(x,y) for x,y in zip(xs[::2],xs[1::2]))<=cfg['max_perfect']


def structural(data, lines):
    for part, entries in data.get('lyrics', {}).items():
        attacks = {a for a, _, x in lines[part] if x}
        aligned = all(q(row['onset']) in attacks for row in entries)
        yield 'lyrics:' + part, [], lambda valid=aligned: valid
    if 'first_species' in data:
        yield from first_species(data['first_species'],lines)
    if 'media' in data:
        yield from media_constraints(data,lines)
    if 'ensemble' in data:
        from .ensemble import constraints
        yield from constraints(data, lines)
    for entry in data.get('layers', []):
        start,stop = section_span(data,entry['section'])
        changes = {start:0,stop:0}
        for line in lines.values():
            for a,b,x in line:
                if not x or b<=start or stop<=a:
                    continue
                a,b = max(a,start),min(b,stop)
                changes[a] = changes.get(a,0)+1
                changes[b] = changes.get(b,0)-1
        count = 0
        for time in sorted(changes)[:-1]:
            count += changes[time]
            yield 'sounding_parts', [], lambda d=entry,n=count: d['minimum']<=n<=d['maximum']
    for entry in data.get('densities', []):
        a,b = section_span(data,entry['section'])
        count = sum(1 for t,_,x in lines[entry['part']] if x and a<=t<b)
        yield 'attack_count', [], lambda d=entry,n=count: d['minimum']<=n<=d['maximum']
    for p,cfg in data.get('orchestra',{}).items():
        _,lo,hi = DESKS[cfg['desk']]
        if cfg['technique'] == 'harmonic':
            lo += 12
        notes = [(a,b,x) for a,b,x in lines[p] if x]
        yield 'instrument_active', [], lambda n=len(notes): n>0
        for a,b,x in notes:
            ok = not (cfg['technique']=='flutter' and b-a<1 or cfg['technique']=='pizzicato' and b-a>2)
            yield 'instrument', [x], lambda k,l=lo,h=hi,o=ok: o and l <= k <= h
    yield from texture_constraints(data, lines, data.get('textures', []))
    yield from _motives(data, lines)
    yield from contour_constraints(data, lines, data.get('contours', []))


def texture_constraints(data, lines, entries):
    for entry in entries:
        p, role = entry['part'], entry['role']
        t,u = section_span(data,entry['section'])
        row = [(a,b,x) for a,b,x in lines[p] if a<u and t<b]
        if role == 'silent':
            yield 'silent', [], lambda row=row: all(not x for _,_,x in row)
            continue
        yield 'role_active', [], lambda row=row: any(x for _,_,x in row)
        for a,b,x in row:
            if not x:
                continue
            if role in ('melody','bass'):
                for other,line in lines.items():
                    if other == p or other in data.get('drum_parts',()):
                        continue
                    for r,s,y in line:
                        if y and max(a,r,t)<min(b,s,u):
                            yield 'texture_'+role,[x,y],lambda k,l,high=role=='melody': k>=l if high else k<=l
            if role == 'bass':
                for i,span in enumerate(track(data)):
                    if max(a,t,q(span['start']))<min(b,u,q(span['end'])):
                        yield 'texture_bass',[x,f'h:{i}'],lambda k,s,i=i: k%12==bass_pc(data,i,s)


def _motives(data, lines):
    for i,link in enumerate(data.get('motives',[])):
        t,u,v = map(q,(link['start'],link['end'],link['at']))
        dur = u-t
        factor = q(link['stretch'])
        src = fragment(lines[link['part']],t,u)
        dst = fragment(lines[link['target']],v,v+dur*factor)
        ok = valid_window(src,dur) and valid_window(dst,dur*factor)
        if link['reverse']:
            src = [(dur-b,dur-a,x) for a,b,x in reversed(src)]
        matches: Iterable[Any]
        if 'anchors' in link:
            ok = ok and all(a < len(src) and b < len(dst) and src[a][2] and dst[b][2]
                            for a,b in link['anchors'])
            matches = ((src[a], dst[b]) for a,b in link['anchors'])
        else:
            ok = ok and len(src)==len(dst) and all((a*factor,b*factor,bool(x))==(r,s,bool(y))
                                                    for (a,b,x),(r,s,y) in zip(src,dst))
            matches = zip(src,dst)
        yield 'motive_window',[],lambda ok=ok: ok
        if not ok:
            continue
        for (_,_,x),(_,_,y) in matches:
            if x:
                yield 'motive',[x,y],lambda k,l,n=link['transpose'],axis=link['axis']: l==(k if axis is None else 2*axis-k)+n


def contour_constraints(data, lines, entries):
    for entry in entries:
        p = entry['part']
        start,end = section_span(data,entry['section'])
        contour_notes = [(a,x) for a,_,x in lines[p] if x and start<=a<end]
        if not contour_notes:
            yield 'phrase_silent',[],lambda: False
            continue
        peak = entry['peak']
        if peak is not None:
            top = next((x for a,x in contour_notes if a==q(peak)),None)
            yield 'climax_onset',[],lambda top=top: top is not None
            if top:
                for _,x in contour_notes:
                    if x!=top:
                        yield 'climax',[top,x],lambda a,b: a>b
        degree = entry['ending']
        if degree:
            t,x = contour_notes[-1]
            pc = scale(local_key(data,t))[degree-1]
            yield 'phrase_ending',[x],lambda k,pc=pc: k%12==pc


def strength(data,t):
    n,d = data['meters'][bar_at(data,t)] if 'meters' in data else data['meter']
    beat = beat_at(data, t) * d / 4
    if beat == 0:
        return 4
    if n==4 and beat==2:
        return 3
    return 2 if beat.denominator==1 else 1 if beat.denominator==2 else 0


def _step(x,y):
    c,d = y[0]-x[0], y[1]-x[1]
    return abs(d)==1 and abs(c) in (1,2) and c*d>0


def _leap(x,y):
    c,d = y[0]-x[0], y[1]-x[1]
    return abs(d)>=2 and abs(c)>=3 and c*d>0


def _ornament(left,mid,right,j):
    if not left or not right or not left['stable'] or not right['stable']:
        return False
    a,b,c = [r['notes'][j] for r in (left,mid,right)]
    x,y,z = [r['notes'][1-j] for r in (left,mid,right)]
    weak = mid['strength'] < min(left['strength'],right['strength'])
    strong = mid['strength'] > max(left['strength'],right['strength'])
    resolves = right['attacks'][j]
    if not mid['attacks'][j]:
        return (strong and left['ids'][j]==mid['ids'][j] and x!=y and y==z
                and resolves and _step(b,c) and c[0]<b[0])
    if weak and x==y and y!=z and a!=b and b==c:
        return True
    if not resolves or y!=z:
        return False
    motion = (b[0]-a[0])*(c[0]-b[0])
    if strong and _leap(a,b) and _step(b,c) and motion<0:
        return True
    return weak and x==y and _step(a,b) and (
        _step(b,c) and (motion>0 or a==c) or _leap(b,c) and motion<0)


def _pair_valid(frames, notes, i, j):
    ds: list[dict | None] = [None]
    for accent,active,attacks in frames:
        ids = active[i],active[j]
        if not all(ids):
            if ds[-1]:
                ds.append(None)
            continue
        a,b = map(notes.get,ids)
        low,high = (a,b) if a[0]<=b[0] else (b,a)
        interval = ((high[1]-low[1])%7,(high[0]-low[0])%12)
        upper = any(notes[v][0]<low[0] for v in active if v)
        stable = interval in ((0,0),(2,3),(2,4),(4,7),(5,8),(5,9)) or upper and interval==(3,5)
        old = ds[-1]
        if old and old['ids']==ids and old['stable']==stable:
            continue
        if old and interval in ((0,0),(4,7)) and old['interval']==interval:
            p,q = old['notes']
            if (a[0]-p[0])*(b[0]-q[0])>0:
                return False
        ds.append(dict(ids=ids,notes=(a,b),stable=stable,interval=interval,strength=accent,
                       attacks=(attacks[i],attacks[j])))
    ds.append(None)
    return all(not m or m['stable'] or _ornament(l,m,r,0) or _ornament(l,m,r,1)
               for l,m,r in zip(ds,ds[1:],ds[2:]))


def counterpoint(data,lines,pitch):
    if data.get('suspensions'):
        yield from suspension_steps(data, lines, pitch)
    if not data.get('polyphony'):
        return
    frames = []
    for t in sorted({a for line in lines.values() for a,_,_ in line}):
        current = [next(((a,x) for a,b,x in line if a<=t<b),(t,None)) for line in lines.values()]
        frames.append((strength(data,t),[x for _,x in current],[a==t for a,_ in current]))
    onsets = {v:a for line in lines.values() for a,_,v in line if v}
    harmonies = {v:f'h:{slot(data,t)}' for v,t in onsets.items()}
    names = list(onsets)+list(dict.fromkeys(harmonies.values()))
    for i,j in combinations(range(len(lines)),2):
        def valid(*args,i=i,j=j):
            values = dict(zip(names,args))
            notes = {}
            for v,h in harmonies.items():
                p = pitch(v,values[v],values[h])
                notes[v] = values[v],7*p['octave']+'CDEFGAB'.index(p['letter'])
            return _pair_valid(frames,notes,i,j)
        yield f'poly_{i}_{j}',names,valid
