from fractions import Fraction
from itertools import combinations

from .generator_harmony import local_key, slot, tones
from .generator_plan import Grammar, Note, Relative, Rest, event_data, pair, q, scale, section_bars


DESKS = {'violin': (40,55,96), 'viola': (41,48,84), 'cello': (42,36,76), 'flute': (73,60,93)}


def instruments(data):
    return [dict(name=d['desk'],program=DESKS[d['desk']][0],range=list(DESKS[d['desk']][1:]))
            for p in data['names'] for d in [data['orchestra'][p]]]


def section_span(data, section):
    bars = section_bars(data,section)
    return q(data['width'])*bars.start, q(data['width'])*bars.stop


def phrase_rows(data, entry):
    part, section = entry['part'], entry['section']
    bar = section_bars(data,section).start
    key = local_key(data,bar*q(data['width']))
    return Grammar(**entry['grammar']).expand(context=dict(part=part,section=section,bar=bar,key=key))


def arrangement(data, part, bar):
    for entry in data.get('textures',[]):
        if entry['part'] == part and bar in section_bars(data,entry['section']):
            return entry


def pattern(data, entry):
    if entry['role'] == 'silent':
        return [event_data(Rest(data['width']))]
    order = entry['pattern']
    duration = q(data['width'])/len(order)
    return [event_data(Note(Relative('chord',n),duration) if n else Rest(duration)) for n in order]


def fragment(line, start, stop):
    return [(a-start,b-start,x) for a,b,x in line if start <= a < stop]


def valid_window(xs, duration):
    return bool(xs) and xs[0][0] == 0 and xs[-1][1] == duration


def structural(data, lines):
    for p,cfg in data.get('orchestra',{}).items():
        _,lo,hi = DESKS[cfg['desk']]
        if cfg['technique'] == 'harmonic':
            lo += 12
        notes = [(a,b,x) for a,b,x in lines[p] if x]
        yield 'instrument_active', [], lambda n=len(notes): n>0
        for a,b,x in notes:
            ok = not (cfg['technique']=='flutter' and b-a<1 or cfg['technique']=='pizzicato' and b-a>2)
            yield 'instrument', [x], lambda k,l=lo,h=hi,o=ok: o and l <= k <= h
    for entry in data.get('textures',[]):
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
                    if other == p:
                        continue
                    for r,s,y in line:
                        if y and max(a,r,t)<min(b,s,u):
                            yield 'texture_'+role,[x,y],lambda k,l,high=role=='melody': k>=l if high else k<=l
            if role == 'bass':
                i = slot(data,a)
                yield 'texture_bass',[x,f'h:{i}'],lambda k,s,i=i: k%12==tones(data,i,s)[0]
    for i,link in enumerate(data.get('motives',[])):
        t,u,v = map(q,(link['start'],link['end'],link['at']))
        dur = u-t
        factor = q(link['stretch'])
        src = fragment(lines[link['part']],t,u)
        dst = fragment(lines[link['target']],v,v+dur*factor)
        ok = valid_window(src,dur) and valid_window(dst,dur*factor) and len(src)==len(dst)
        if link['reverse']:
            src = [(dur-b,dur-a,x) for a,b,x in reversed(src)]
        ok = ok and all((a*factor,b*factor,bool(x))==(r,s,bool(y)) for (a,b,x),(r,s,y) in zip(src,dst))
        yield 'motive_window',[],lambda ok=ok: ok
        if not ok:
            continue
        for (_,_,x),(_,_,y) in zip(src,dst):
            if x:
                yield 'motive',[x,y],lambda k,l,n=link['transpose'],axis=link['axis']: l==(k if axis is None else 2*axis-k)+n
    for entry in data.get('contours',[]):
        p = entry['part']
        start,end = section_span(data,entry['section'])
        notes = [(a,x) for a,_,x in lines[p] if x and start<=a<end]
        if not notes:
            yield 'phrase_silent',[],lambda: False
            continue
        peak = entry['peak']
        if peak is not None:
            top = next((x for a,x in notes if a==q(peak)),None)
            yield 'climax_onset',[],lambda top=top: top is not None
            if top:
                for _,x in notes:
                    if x!=top:
                        yield 'climax',[top,x],lambda a,b: a>b
        degree = entry['ending']
        if degree:
            t,x = notes[-1]
            pc = scale(local_key(data,t))[degree-1]
            yield 'phrase_ending',[x],lambda k,pc=pc: k%12==pc
    if data.get('polyphony'):
        yield from counterpoint(data,lines)


def strength(data,t):
    n,d = data['meter']
    beat = t % q(data['width']) * d / 4
    if beat == 0:
        return 4
    if n==4 and beat==2:
        return 3
    return 2 if beat.denominator==1 else 1 if beat.denominator==2 else 0


def treatment(notes, accents, linked):
    def stable(x,y):
        return abs(x-y)%12 in (0,3,4,7,8,9)
    if len(notes)==2:
        return stable(*notes)
    a,b,x,y,c,d = notes
    if stable(x,y):
        return True
    if not stable(a,b) or not stable(c,d):
        return False
    left,mid,right = accents
    for i,(p,q,r,s,t,u) in enumerate(((a,x,c,b,y,d),(b,y,d,a,x,c))):
        if t != u or linked[i+2] or abs(q-r) not in (1,2):
            continue
        if mid < min(left,right) and s==t and not linked[i] and abs(p-q) in (1,2) and (p==r or (q-p)*(r-q)>0):
            return True
        if mid > max(left,right) and linked[i] and s!=t and q>r:
            return True
    return False


def counterpoint(data,lines):
    for left,right in combinations(lines.values(),2):
        times = sorted({a for line in (left,right) for a,_,_ in line})
        frames = [(t,tuple(next((x for a,b,x in line if a<=t<b),None) for line in (left,right))) for t in times]
        for i,(t,mid) in enumerate(frames):
            if not all(mid):
                continue
            prev = frames[i-1][1] if i else ()
            post = frames[i+1][1] if i+1<len(frames) else ()
            if prev and all(prev):
                yield 'poly_parallel',list(prev+mid),lambda a,b,x,y: not (
                    (a-x)*(b-y)>0 and abs(a-b)%12==abs(x-y)%12 and abs(a-b)%12 in (0,7))
            if not prev or not post or not all(prev+post):
                yield 'consonance',list(mid),lambda a,b: treatment([a,b],(),())
                continue
            accents = tuple(strength(data,s) for s,_ in frames[i-1:i+2])
            linked = tuple(x==y for pair in (prev,post) for x,y in zip(mid,pair))
            yield 'dissonance',list(prev+mid+post),lambda *ks,a=accents,l=linked: treatment(ks,a,l)
