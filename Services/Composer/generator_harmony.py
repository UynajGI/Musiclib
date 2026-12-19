from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import re

from .generator_plan import bar_at, boundary, pair, q, scale, section_bars, spell, triad


DEGREES = 'I II III IV V VI VII'.split()
CADENCES = ('perfectAuthentic', 'imperfectAuthentic', 'half', 'phrygianHalf', 'plagal', 'deceptive')


@dataclass(frozen=True)
class Chord:
    symbol: str
    inversion: int = 0

    @property
    def label(self):
        return self.symbol + (f'@{self.inversion}' if self.inversion else '')

    def tones(self, key):
        return analyze(key, self.label)['tones']


def analyze(key, symbol):
    match = re.fullmatch(r'(borrowed:)?([ivIV]+)(7|9|11|13)?(?:/([ivIV]+))?(?:@([123]))?', symbol)
    if not match:
        raise ValueError('invalid chord: ' + symbol)
    borrowed, roman, size, applied, inv = match.groups()
    d = DEGREES.index(roman.upper())
    pcs = scale(key)
    count = (int(size or 5) + 1) // 2
    inversion = int(inv or 0)
    if inversion >= count or applied and (borrowed or roman != 'V'):
        raise ValueError('invalid inversion or applied dominant')
    target = DEGREES.index(applied.upper()) if applied else 0
    major = key.endswith('major')
    source = pcs
    if borrowed:
        major = not major
        source = scale(key.split()[0] + (' major' if major else ' minor'))
    dominant = d == 4 and major or roman == 'V' and not borrowed
    if dominant and not borrowed:
        d = (target + 4) % 7
        tones = [(pcs[target] + i) % 12 for i in (7, 11, 2, 5, 9, 0, 4)[:count]]
    else:
        tones = [source[(d + 2 * i) % 7] for i in range(count)]
    if borrowed and set(tones) <= set(pcs):
        raise ValueError('borrowed chord requires an altered tone')
    if applied and (target == 0 or (pcs[(target + 4) % 7] - pcs[target]) % 12 != 7 or set(tones) <= set(pcs)):
        raise ValueError('invalid secondary dominant')
    region = 'D' if dominant or d == 6 and major else 'P' if d in (1, 3) else 'T' if d in (0, 2, 5) else None
    result = dict(key=key, degree=d, tones=tones, inversion=inversion, bass=tones[inversion],
                  seventh=tones[3] if count >= 4 else None, applied=target if applied else None,
                  target=pcs[target] if region == 'D' else None, region=region,
                  dominant=dominant and not applied, tonic=d == 0 and count == 3 and not applied and not borrowed)
    if borrowed:
        result['borrowed'] = True
    return result


def progression(data, slots, keys, cadence, chorale, functional):
    end = boundary(data, data['bars'])
    if cadence and (cadence not in CADENCES or len(slots) < 2):
        raise ValueError('invalid final cadence')
    if chorale not in (False, True, 'figured'):
        raise ValueError('unknown chorale style')
    if chorale and len(data['names']) != 4:
        raise ValueError('chorale requires SATB order')
    regions = {i: key for name, key in keys.items() for i in section_bars(data, name)}
    rows, t = [], Fraction(0)
    for dur, choices in slots:
        stop = t + q(dur)
        if stop <= t or stop > end or not choices:
            raise ValueError('invalid harmonic span')
        key = regions.get(bar_at(data, t), data['key'])
        if any(t < boundary(data, b) < stop and regions.get(b, data['key']) != key for b in range(data['bars'])):
            raise ValueError('split chord at key change')
        if isinstance(choices, (str, Chord)):
            choices = [choices]
        values = list(dict.fromkeys(x.label if isinstance(x, Chord) else x for x in choices))
        for symbol in values:
            a = analyze(key, symbol)
            if chorale and len(a['tones']) > 4:
                raise ValueError('chorale requires triads or sevenths')
        rows.append(dict(start=pair(t), end=pair(stop), choices=values, key=key))
        t = stop
    if t != end:
        raise ValueError('harmony must cover the form')
    result = dict(track=rows, chords=list(dict.fromkeys(s for r in rows for s in r['choices'])),
                  cadence=cadence, chorale=chorale is True, functional=bool(chorale or functional))
    if chorale == 'figured' or 'figured' in data:
        result['figured'] = chorale == 'figured'
    return result


def track(data):
    if 'track' in data:
        return data['track']
    return [dict(start=pair(boundary(data, i)), end=pair(boundary(data, i+1)), key=data['key'], choices=data['chords'])
            for i in range(data['bars'])]


def slot(data, t):
    if 'track' not in data:
        return bar_at(data, t)
    return next((i for i, x in enumerate(data['track']) if q(x['start']) <= t < q(x['end'])), len(data['track'])-1)


def local_key(data, t):
    return data['track'][slot(data, t)]['key'] if 'track' in data else data['key']


def tones(data, i, symbol):
    if 'track' in data:
        return analyze(data['track'][i]['key'], symbol)['tones']
    return triad(data['key'], symbol)


def bass_pc(data, i, symbol):
    if 'track' in data:
        return analyze(data['track'][i]['key'],symbol)['bass']
    return triad(data['key'],symbol)[0]


def spelled(a, k):
    key = a['key']
    if k % 12 not in a['tones']:
        return spell(key, k)
    letters = 'CDEFGAB'
    index = letters.index(key[0]) + a['degree'] + 2 * a['tones'].index(k % 12)
    natural = (0, 2, 4, 5, 7, 9, 11)[index % 7]
    alt = (k - natural + 6) % 12 - 6
    return dict(letter=letters[index % 7], alter=alt, octave=(k-natural-alt)//12-1)


def connects(a, b):
    if a['applied'] is not None:
        return (a['target'] == b['tones'][0] and b['applied'] is None
                and (a['key'] != b['key'] or not b.get('borrowed')))
    if a['key'] != b['key']:
        return True
    if a['tonic'] and a['inversion'] == 2:
        return b['dominant']
    if b['tonic'] and b['inversion'] == 2:
        return a['region'] == 'P'
    if a['degree'] == 3 and len(a['tones']) == 3 and b['tonic']:
        return True
    return (a['region'], b['region']) in {('T','T'), ('T','P'), ('T','D'), ('P','P'), ('P','D'), ('D','D'), ('D','T')}


def cadence_ok(form, a, b, k):
    if a['key'] != b['key'] or not connects(a,b) or k % 12 not in b['tones']:
        return False
    root = a['inversion'] == b['inversion'] == 0
    iv = a['degree'] == 3 and len(a['tones']) == 3 and a['applied'] is None
    if form == 'plagal':
        return iv and b['tonic'] and root
    if form == 'deceptive':
        return (a['dominant'] and b['degree'] == 5 and len(b['tones']) == 3 and not b['inversion']
                and b['applied'] is None and not b.get('borrowed'))
    if form in ('half', 'phrygianHalf'):
        half = not a['dominant'] and b['dominant'] and not b['inversion'] and len(b['tones']) == 3
        return half and (form == 'half' or iv and not a.get('borrowed') and a['inversion'] == 1
                         and a['key'].endswith('minor'))
    perfect = root and k % 12 == b['tones'][0]
    return a['dominant'] and b['tonic'] and b['inversion'] != 2 and perfect == (form == 'perfectAuthentic')


def section_cadence(plan, section, kind):
    if not isinstance(section, str) or not section or kind not in CADENCES:
        raise ValueError('expected a named section and a known cadence')
    requests = plan.data.get('section_cadences', {})
    if section in requests and requests[section] != kind:
        raise ValueError('conflicting section cadences: ' + section)
    return plan._update(section_cadences={**requests, section: kind})


def section_cadence_slots(data):
    requests = data['section_cadences']
    rows = data.get('track')
    if (data['version'] < 2 or not isinstance(requests, dict) or not requests
            or not isinstance(rows, list) or not rows or not harmony_parts(data)):
        raise ValueError('section cadences require a progression and a pitched part')
    ends = {}
    cursor = Fraction(0)
    for i, row in enumerate(rows):
        if (not isinstance(row, dict) or q(row.get('start')) != cursor or q(row.get('end')) <= cursor
                or not row.get('key') or not row.get('choices')):
            raise ValueError('invalid section cadence progression')
        cursor = q(row['end'])
        ends[cursor] = i
    if cursor != boundary(data, data['bars']):
        raise ValueError('section cadence progression must cover the form')
    forms = {len(rows)-1: data['cadence']} if data.get('cadence') else {}
    slots = {}
    for section, kind in requests.items():
        if not isinstance(section, str) or not section or kind not in CADENCES:
            raise ValueError('expected a named section and a known cadence')
        bars = section_bars(data, section)
        i = ends.get(boundary(data, bars.stop))
        if i is None or i < 1 or q(rows[i-1]['start']) < boundary(data, bars.start):
            raise ValueError('cadence requires two complete closing spans in section: ' + section)
        if forms.setdefault(i, kind) != kind:
            raise ValueError('conflicting section cadences: ' + section)
        slots[section] = i
    return slots


def section_cadence_constraints(data, lines):
    if 'section_cadences' not in data:
        return
    line = lines[harmony_parts(data)[0]]
    for section, i in section_cadence_slots(data).items():
        form = data['section_cadences'][section]
        a, b = data['track'][i-1:i+1]
        left = {s: analyze(a['key'], s) for s in a['choices']}
        right = {s: analyze(b['key'], s) for s in b['choices']}
        t = q(b['start'])
        note = next((x for start, end, x in line if start <= t < end), None)
        names = [f'h:{i-1}', f'h:{i}'] + ([note] if note is not None else [])
        yield 'section_cadence:' + section, names, lambda s, r, k=None, f=form, l=left, m=right: (
            k is not None and cadence_ok(f, l[s], m[r], k))


def distributed(a, keys):
    pcs = [k % 12 for k in keys]
    root, third, fifth, *extra = a['tones']
    if not {root, third, *extra} <= set(pcs):
        return False
    if any(pcs.count((x-1) % 12) > 1 for x in (scale(a['key'])[0], a['target']) if x is not None):
        return False
    if fifth not in pcs:
        return not a['inversion'] and pcs.count(root) == (2 if extra else 3)
    if extra or a['inversion'] == 1:
        return True
    if a['inversion'] == 2:
        return pcs.count(fifth) == 2
    return pcs.count(root) == 2 or a['degree'] == 5 and not a.get('borrowed') and pcs.count(third) == 2


def _diatonic(pitch):
    return 7 * pitch['octave'] + 'CDEFGAB'.index(pitch['letter'])


def resolution(a, b, x, y, version, *, chorale=False):
    up = y == x + 1
    down = y is not None and x - y in (1, 2)
    held = y == x
    if chorale and y is not None:
        src, dst = spelled(a, x), spelled(b, y)
        steps = _diatonic(dst) - _diatonic(src)
        up = up and steps == 1
        down = down and steps == -1
        held = src == dst
    if a['target'] is not None and (x+1) % 12 == a['target']:
        return up or held and a['target'] == b['target']
    if x % 12 == a['seventh']:
        return down or held and a['seventh'] == b['seventh']
    if a['tonic'] and a['inversion'] == 2 and x % 12 in a['tones'][:2]:
        root = x % 12 == a['tones'][0]
        dest = scale(a['key'])[6 if root else 1]
        if version >= 2 and root:
            dest = (a['tones'][0] - 1) % 12
        return down and y % 12 == dest
    return True


def motion(x, y, u, v, outer):
    if (x-u)*(y-v) <= 0 or (u-v) % 12 not in (0,7):
        return True
    return (x-y) % 12 != (u-v) % 12 and (not outer or abs(x-u) <= 2)


def suspension(plan, part, *, slot):
    data = plan.data
    requests = [*data.get('suspensions', []), dict(slot=slot, part=part)]
    suspension_slots({**data, 'suspensions': requests})
    return plan._update(suspensions=requests)


def suspension_slots(data):
    if 'suspensions' not in data:
        return {}
    requests = data['suspensions']
    if (data['version'] < 2 or data.get('figured') is not True or data.get('chorale') is not False
            or len(data['names']) != 4 or not isinstance(data.get('track'), list)
            or not isinstance(requests, list) or not requests):
        raise ValueError('suspensions require a figured SATB progression')
    slots = {}
    for entry in requests:
        if (not isinstance(entry, dict) or set(entry) != {'slot', 'part'}
                or type(entry['slot']) != int or not 0 < entry['slot'] < len(data['track'])
                or entry['slot'] in slots or entry['part'] not in data['names'][:3]):
            raise ValueError('expected one upper voice per noninitial suspension slot')
        slots[entry['slot']] = entry['part']
    return slots


def suspension_spans(data, part):
    requests = suspension_slots(data)
    starts = [q(row['start']) if requests.get(i) != part else (q(row['start']) + q(row['end'])) / 2
              for i, row in enumerate(data['track'])]
    return zip(starts, [*starts[1:], q(data['track'][-1]['end'])], strict=True)


def _suspension_events(line, t, stop):
    for j, (start, end, held) in enumerate(line):
        if start < t < end and held:
            target = line[j+1][2] if end < stop and j+1 < len(line) else None
            return start, held, end, target
    return None, None, None, None


def suspension_steps(data, lines, pitch):
    for i, part in suspension_slots(data).items():
        row = data['track'][i]
        start, held, _, target = _suspension_events(lines[part], q(row['start']), q(row['end']))
        if held and target:
            def step(a, b, x, y, u=held, v=target):
                return x-y in (1, 2) and _diatonic(pitch(u, x, a)) - _diatonic(pitch(v, y, b)) == 1
            yield 'suspension_step', [f'h:{slot(data, start)}', f'h:{i}', held, target], step


def _figures(lines, t, stop, points, h, table, distribution_at):
    for line in lines.values():
        for i,(a,b,x) in enumerate(line):
            if not t < a < stop or not x:
                continue
            left = line[i-1][2] if i else None
            right = line[i+1][2] if i+1<len(line) and b<stop else None
            if not left or not right:
                yield 'figure_anchor', [h,x], lambda s,k: k%12 in table[s]['tones']
                continue
            def ornament(s, u, v, w):
                tones = table[s]['tones']
                if v%12 in tones:
                    return True
                return (u%12 in tones and w%12 in tones and abs(u-v) in (1,2) and abs(v-w) in (1,2)
                        and (u == w or (v-u)*(w-v)>0))
            yield 'figure_resolution', [h,left,x,right], ornament
    previous = None
    for point in sorted(points):
        current = [next((x for a,b,x in line if a<=point<b), None) for line in lines.values()]
        if None in current:
            yield 'figure_gap', [h], lambda _: False
            continue
        for x,(lo,hi) in zip(current, ((60,79),(55,74),(48,67),(40,60))):
            yield 'register', [x], lambda k,l=lo,u=hi: l<=k<=u
        for x,y,n in zip(current,current[1:],(12,12,19)):
            yield 'spacing', [x,y], lambda a,b,d=n: 0<=a-b<=d
        if point == distribution_at:
            yield 'distribution', [h,*current], lambda s,*ks: distributed(table[s],ks)
            if point != t:
                for x in current:
                    yield 'chord_tone', [h,x], lambda s,k: k%12 in table[s]['tones']
        if previous:
            for x,y in zip(previous,current):
                yield 'figure_leap', [x,y], lambda a,b: abs(a-b)<=12
            for j,k in combinations(range(4),2):
                yield 'figure_motion', [previous[j],previous[k],current[j],current[k]], lambda *xs,o=(j,k)==(0,3): motion(*xs,o)
        previous = current


def harmony_parts(data):
    return [p for p in data['names'] if p not in data.get('drum_parts',()) and p != data.get('pedal_bass')]


def harmony_windows(data, lines):
    starts = {a for line in lines.values() for a,_,_ in line} if data['chorale'] else set()
    for i, row in enumerate(data['track']):
        t, u = q(row['start']), q(row['end'])
        cuts = [t, *sorted(p for p in starts if t < p < u), u]
        for a,b in zip(cuts, cuts[1:]):
            yield i, a, b


def harmony_constraints(data, lines):
    suspensions = suspension_slots(data)
    if 'track' not in data:
        return
    satb = data['chorale']
    harmonic = {p:lines[p] for p in harmony_parts(data)}
    if 'pedal_bass' in data:
        pedal = lines[data['pedal_bass']]
        if len(pedal)!=1 or pedal[0][0]!=0 or pedal[0][1]!=boundary(data,data['bars']) or not pedal[0][2]:
            yield 'pedal_duration', [], lambda: False
        else:
            x = pedal[0][2]
            final_slot = len(data['track'])-1
            yield 'pedal_root', ['h:0',x], lambda s,k: k%12 == tones(data,0,s)[0]
            yield 'pedal_return', [f'h:{final_slot}',x], lambda s,k: k%12 in tones(data,final_slot,s)
            for line in harmonic.values():
                for _,_,y in line:
                    if y:
                        yield 'pedal_register', [x,y], lambda low,high: low <= high
    lines = harmonic
    before = None
    for i, t, stop in harmony_windows(data, lines):
        row = data['track'][i]
        attack = t == q(row['start'])
        h = f'h:{i}'
        table = {s: analyze(row['key'], s) for s in row['choices']}
        now = [next((x for a,b,x in line if a <= t < b), None) for line in lines.values()]
        sounding = [x for x in now if x]
        points = {t} | {a for line in lines.values() for a,_,_ in line if t<a<stop}
        held, target, distribution_at = None, None, t
        if data.get('lead_sheet'):
            yield 'actual_inversion', [h, *sounding], lambda s, *ks, m=table: bool(ks) and min(ks) % 12 == m[s]['bass']
            for line in lines.values():
                for a, b, x in line:
                    if x and a < stop and t < b:
                        yield 'chord_tone', [h, x], lambda s, k, m=table: k % 12 in m[s]['tones']
            continue
        if i in suspensions:
            line = lines[suspensions[i]]
            _, held, distribution_at, target = _suspension_events(line, t, stop)
            if not held:
                yield 'suspension_hold', [h], lambda _: False
            else:
                prev, _, left = before
                yield 'suspension_preparation', [prev,held], lambda s,k,m=left: k%12 in m[s]['tones']
                yield 'suspension_hold', [h,held], lambda s,k,m=table: k%12 not in m[s]['tones']
                if not target:
                    yield 'suspension_resolution', [h,held], lambda s,k: False
                else:
                    yield 'suspension_resolution', [h,held,target], lambda s,k,y,m=table: (
                        k-y in (1,2) and y%12 in m[s]['tones'])
        if data.get('figured'):
            yield from _figures(lines, t, stop, points, h, table, distribution_at)
        for point in sorted(points):
            active = [x for line in lines.values() for a,b,x in line if a<=point<b and x]
            yield 'actual_inversion', [h,*active], lambda s,*ks,m=table: bool(ks) and min(ks)%12==m[s]['bass']
        for x in sounding:
            if x != held:
                yield 'chord_tone', [h,x], lambda s,k,m=table: k%12 in m[s]['tones']
        if satb:
            if len(sounding) != 4 or any(not any(a <= t and stop <= b and x for a,b,x in line) for line in lines.values()):
                yield 'chorale_duration', [h], lambda _: False
                return
            for x, (lo,hi) in zip(now, ((60,79),(55,74),(48,67),(40,60))):
                yield 'register', [x], lambda k,l=lo,u=hi: l <= k <= u
            for x,y,n in zip(now,now[1:],(12,12,19)):
                yield 'spacing', [x,y], lambda a,b,d=n: 0 <= a-b <= d
            yield 'inversion', [h,now[-1]], lambda s,k,m=table: k%12 == m[s]['bass']
            yield 'distribution', [h,*now], lambda s,*ks,m=table: distributed(m[s],ks)
        if before:
            prev, old, left = before
            if attack and data['functional']:
                yield 'function', [prev,h], lambda s,r,l=left,m=table: connects(l[s],m[r])
            if attack and data['cadence'] and i == len(data['track'])-1:
                yield 'cadence', [prev,h,*now[:1]] if now[0] else [prev,h], lambda s,r,k=None,l=left,m=table: (
                    k is not None and cadence_ok(data['cadence'],l[s],m[r],k))
            for x,y in zip(old,now):
                if satb and attack and x == y and row['key'] != data['track'][i-1]['key']:
                    yield 'spelling', [prev,h,x], lambda s,r,k,l=left,m=table: spelled(l[s],k) == spelled(m[r],k)
                if x and attack:
                    dest = target if x == held else y
                    yield 'resolution', [prev,h,x]+([dest] if dest else []), lambda s,r,u,v=None,l=left,m=table: resolution(
                        l[s], m[r], u, v, data['version'], chorale=satb)
                if satb or data.get('figured') and x and y:
                    yield 'leap', [x,y], lambda a,b: abs(a-b) <= 12
            if satb or data.get('figured') and all(old) and all(now):
                for j,k in combinations(range(4),2):
                    yield 'voice_leading', [old[j],old[k],now[j],now[k]], lambda *xs,o=(j,k)==(0,3): motion(*xs,o)
                    if k == j+1:
                        for x,y in ((old[j],now[k]),(now[j],old[k])):
                            yield 'overlap', [x,y], lambda a,b: a >= b
        last = [next((x for a,b,x in line if a < stop <= b),None) for line in lines.values()]
        before = h, last, table
