from copy import deepcopy
from fractions import Fraction
from itertools import combinations
from random import Random

if __package__:
    from . import composer as c
else:
    import composer as c


def _pair(value):
    return [value.numerator, value.denominator]


def transform(events, *, reverse=False, axis=None, shift=0, stretch=(1, 1)):
    result = deepcopy(events)
    if reverse:
        result.reverse()
    for event in result:
        duration = c.rational(event['duration']) * Fraction(*stretch)
        if duration <= 0:
            raise ValueError('nonpositive motif duration')
        event['duration'] = _pair(duration)
        if event['pitch'] and (shift or axis is not None):
            key = c._midi_pitch(event['pitch'])
            event['pitch'] = c._pitch_from_midi((key if axis is None else 2*axis-key) + shift)
    return result


def _triad(scale, degree):
    return [scale[(degree+i) % 7] for i in (0,2,4)]


def prepare(theme, *, tonic, mode, meter, parts, sections, tempo=96, transforms=None, rules=()):
    c.validate_score(theme)
    if len(theme['voices']) != 1 or not parts or not sections:
        raise ValueError('expected one theme and nonempty parts and sections')
    intervals = {'minor':[0,2,3,5,7,8,10], 'major':[0,2,4,5,7,9,11]}[mode]
    scale = [(tonic+i) % 12 for i in intervals]
    width = 4 * c.rational(meter)
    source = theme['voices'][0]
    slots, form = [], []
    start = Fraction(0)
    parts = [{'program':0, **part} for part in parts]
    ranges = [part['range'] for part in parts]
    if width <= 0 or any(not 0 <= lo <= hi <= 127 for lo,hi in ranges):
        raise ValueError('invalid meter or instrument ranges')
    for section in sections:
        name, bars, voice = section['id'], section['bars'], section['voice']
        if type(bars) is not int or bars < 1 or not 0 <= voice < len(parts) or any(s['id']==name for s in form):
            raise ValueError('invalid or duplicate section: ' + name)
        motif = transform(source, **section.get('transform', {}))
        if name in (transforms or {}):
            motif = transforms[name](motif)
        c.validate_score(dict(version=1,voices=[motif]))
        if any(not e['pitch'] for e in motif):
            raise ValueError('voicing needs a pitched theme')
        form.append(dict(id=name,start=_pair(start),end=_pair(start+bars*width)))
        progression = section.get('chords')
        if progression is not None and (len(progression)!=bars or any(d not in range(7) for d in progression)):
            raise ValueError('provide a scale degree (0..6) per bar')
        index = 0
        for bar in range(bars):
            remaining = width
            while remaining:
                event = motif[index % len(motif)]
                pitch = event['pitch']
                key = c._midi_pitch(pitch)
                duration = min(remaining,c.rational(event['duration']))
                if key % 12 not in scale:
                    raise ValueError(f'non-scale motif pitch {key} in {name}')
                degree = scale.index(key % 12)
                roots = [(degree-i)%7 for i in (0,2,4)] if progression is None else [progression[bar]]
                cadence = section.get('cadence',False) and bar == bars-1 and duration == remaining
                if cadence:
                    roots = [d for d in roots if d == 0]
                chords = [_triad(scale,d) for d in roots if key % 12 in _triad(scale,d)]
                if not chords:
                    raise ValueError(f'incompatible melody and chord at {start} in {name}')
                slots.append(dict(section=name,voice=voice,pitch=deepcopy(pitch),duration=_pair(duration),
                                  start=_pair(start),source_id=event['id'],chords=chords,cadence=cadence))
                index += 1
                start += duration
                remaining -= duration
    harmony = dict(id='harmonic-layout',version=1,slots=slots,scale=scale,voices=len(parts))
    return c.empty_spec(family='custom',tonic=tonic,mode=mode,instruments=deepcopy(parts),
                        source_materials=[dict(id='theme',events=deepcopy(source))],sections=deepcopy(sections),
                        rules=[dict(id='meter',value=meter), dict(id='tempo',value=tempo),
                               dict(id='form',segments=form),dict(id='pitch-class-set',classes=scale),
                               dict(id='instrument-range',ranges={str(i):r for i,r in enumerate(ranges)}),
                               harmony,*deepcopy(rules)])


def _covers_chord(notes, chord, cadence):
    classes = {n % 12 for n in notes}
    if not classes <= set(chord):
        return False
    if len(classes) == min(3,len(notes)):
        return True
    if not cadence or sum(n % 12 == chord[0] for n in notes) != 2:
        return False
    return len(notes) == 2 or (len(notes) == 3 and chord[1] in classes)


def inspect(score, rule):
    voices, slots = score['voices'], rule['slots']
    if rule['version'] != 1 or len(voices)!=rule['voices'] or any(len(v)!=len(slots) for v in voices):
        return [dict(kind='layout_size_mismatch')], {}
    errors, cadences = [], []
    for i,slot in enumerate(slots):
        events = [v[i] for v in voices]
        where = dict(section=slot['section'],beat=slot['start'],events=[e['id'] for e in events])
        if events[slot['voice']]['pitch'] != slot['pitch'] or any(e['duration']!=slot['duration'] for e in events):
            errors.append(dict(kind='theme_mismatch',voice=slot['voice'],source=slot['source_id'],**where))
        if any(not e['pitch'] for e in events):
            errors.append(dict(kind='missing_chord_tone',**where))
            continue
        notes = [c._midi_pitch(e['pitch']) for e in events]
        if any(a<=b for a,b in zip(notes,notes[1:])):
            errors.append(dict(kind='voice_crossing',**where))
        if not any(_covers_chord(notes,chord,slot['cadence']) for chord in slot['chords']):
            errors.append(dict(kind='chord_mismatch',**where))
        if slot['cadence']:
            if notes[-1]%12 != rule['scale'][0]:
                errors.append(dict(kind='cadence_mismatch',**where))
            else:
                cadences.append(slot['start'])
    return errors, dict(cadences=cadences, checked=len(slots))


def _voicings(slot, ranges):
    fixed = c._midi_pitch(slot['pitch'])
    for chord in slot['chords']:
        rows = [()]
        for vi,(low,high) in enumerate(ranges):
            keys = [fixed] if vi == slot['voice'] else range(low,high+1)
            allowed = [n for n in keys if low<=n<=high and n%12 in chord and
                       (vi!=len(ranges)-1 or not slot['cadence'] or n%12==chord[0])]
            rows = [row+(n,) for row in rows for n in allowed if not row or row[-1]>n]
        for row in rows:
            if _covers_chord(row,chord,slot['cadence']):
                yield row


def _spelling(slot, row):
    return tuple(slot['pitch'] if vi==slot['voice'] else c._pitch_from_midi(key)
                 for vi,key in enumerate(row))


class VoicingConflict(ValueError):
    def __init__(self, details):
        self.details = details
        super().__init__(f'no voicing in explored domain: {details}')


def revoice(project, section, *, pitches=None, seed=0, width=12):
    parent = c.current(project)
    spec = parent['spec']
    score = deepcopy(parent['score'])
    form = next(r for r in spec['rules'] if r['id']=='form')
    region = next((s for s in form['segments'] if s['id']==section),None)
    if region is None or width < 1:
        raise ValueError('unknown section or invalid search width')
    locked = {item['target']['event_id']:item['source'] for item in spec['controls']['locked']}
    fixed, sources, writable = {}, {}, []
    pitches = dict(pitches or {})
    for vi,line in enumerate(score['voices']):
        writable.append(dict(voice=vi,start=region['start'],end=region['end']))
        for i,(start,end,event) in enumerate(c._time_voice(line)):
            eid = event['id']
            if eid in locked or start < c.rational(region['start']) or end > c.rational(region['end']):
                sources[eid] = locked.get(eid,dict(kind='outside-section',version=parent['version_id'],section=section))
                fixed.setdefault(i,{})[vi] = c._midi_pitch(event['pitch'])
            elif eid in pitches:
                fixed.setdefault(i,{})[vi] = pitches.pop(eid)
    if pitches:
        raise ValueError(f'unknown or locked events: {sorted(pitches)}')
    request = dict(spec=spec,seed=seed,budget=dict(width=width))
    proposed = _search(request,fixed,sources,score['voices'])['patch']['score']
    for line,new_line in zip(score['voices'],proposed['voices'],strict=True):
        for old,new in zip(line,new_line,strict=True):
            if old['id'] not in sources:
                old['pitch'] = new['pitch']
    return c.rewrite(project, score, writable=writable, operation='revoice')


def propose(request):
    return _search(request, {}, {}, None)


def _search(request, fixed, sources, original):
    spec = request['spec']
    slots = next(r for r in spec['rules'] if r['id']=='harmonic-layout')['slots']
    ranges = [part['range'] for part in spec['instruments']]
    random = Random(request['seed'])
    rule = next((r for r in spec['rules'] if r['id']=='parallel-perfect'),None)
    weight = c._parallel_weight(rule) if rule else 0
    states = {(): (0,0,())}
    previous = {}
    pairs = list(combinations(range(len(ranges)),2))
    counts = []
    for index,slot in enumerate(slots):
        layer, pitches = {}, {}
        required = fixed.get(index,{})
        rejected = None
        for row in _voicings(slot,ranges):
            if any(row[vi]!=key for vi,key in required.items()):
                continue
            choices = []
            pitches[row] = current = _spelling(slot,row)
            for prev,(penalty,motion,path) in states.items():
                hits = 0
                if prev and rule:
                    last = previous[prev]
                    conflicts = [(i,j) for i,j in pairs if c._parallel_quality(last[i],last[j],current[i],current[j]) is not None]
                    hits = len(conflicts)
                if hits and weight is None:
                    rejected = conflicts[0]
                    continue
                distance = sum(abs(a-b) for a,b in zip(prev,row))
                choices.append((penalty+hits*(weight or 0),motion+distance,path+(row,)))
            if choices:
                layer[row] = min(choices)
        if not layer:
            indices = (index-1,index) if rejected else (index,)
            events = [original[vi][i]['id'] if original else f'v{vi}-s{i}'
                      for i in indices for vi in (rejected or range(len(ranges)))]
            raise VoicingConflict(dict(rule='parallel-perfect' if rejected else 'harmonic-layout',
                                       section=slot['section'],beat=slot['start'],events=events,
                                       locks={eid:sources[eid] for eid in events if eid in sources},
                                       required={str(vi):key for vi,key in required.items()}))
        counts.append(len(layer))
        order = sorted(layer, key=lambda row: (layer[row][:2],random.random()))
        states = {row:layer[row] for row in order[:request['budget']['width']]}
        previous = pitches
    penalty,cost,path = min(states.values(),key=lambda item:item[:2])
    voices = [[] for _ in ranges]
    for i,(slot,row) in enumerate(zip(slots,path)):
        for vi,pitch in enumerate(_spelling(slot,row)):
            voices[vi].append(dict(id=f'v{vi}-s{i}',pitch=pitch,duration=slot['duration'],
                                   source=dict(section=slot['section'],theme_event=slot['source_id'])))
    return dict(patch=dict(score=dict(version=1,voices=voices)),parameters=dict(seed=request['seed'],
                budget=request['budget']),explored=counts,motion_cost=cost,parallel_cost=_pair(penalty))
