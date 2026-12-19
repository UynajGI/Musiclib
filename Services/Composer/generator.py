from __future__ import annotations

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict, deque
from collections.abc import Callable, Iterable, Mapping
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from random import Random
from time import perf_counter
from types import MappingProxyType
import tracemalloc

from . import composer as c
from .generator_check import RevisionChecker, derivations, edit_fields, midi, role_ok, section_at, shape, verify_plan
from .generator_plan import (Plan, Note, Relative, bar_at, bar_size, beat_at, boundary, event_data, pair,
                             part_downbeats, q, rhythm_options, scale, section_bars, spell)
from .generator_rules import accepts, bounds, formal_rules, instances, parallel_rules
from .generator_harmony import (analyze, harmony_constraints, harmony_parts, local_key, section_cadence_constraints,
                                slot, spelled, suspension_slots, suspension_spans, tones, track)
from .generator_structure import arrangement, counterpoint, instruments, pattern, phrase_rows, section_events, structural


def _readonly(value):
    if isinstance(value, dict):
        return MappingProxyType({k: _readonly(v) for k, v in value.items()})
    if isinstance(value, list):
        return tuple(_readonly(v) for v in value)
    return value


def _weighted(values, weights, rng):
    return [x for _, x in sorted(((rng.expovariate(float(w)), x) for x, w in zip(values, weights)), key=lambda t: t[0])]


def _bars(data, part):
    rows = [[] for _ in range(data['bars'])]
    cursor = Fraction(0)
    for item in data['lines'].get(part, []):
        rows[bar_at(data, cursor)].append(item)
        cursor += q(item['duration'])
    return rows


def _options(data, part, bar, material, rng):
    phrase = next((e for e in data.get('phrases',[]) if e['part']==part and bar in section_bars(data,e['section'])),None)
    if phrase:
        if bar != section_bars(data,phrase['section']).start:
            return [dict(items=[],derivations=[])]
        rows = phrase_rows(data,phrase)
        ordered = _weighted(rows,[q(r['probability']) for r in rows],rng)
        return [dict(items=[dict(event_data(Note(duration=d)),rest=role=='R') for role,d in r['events']],
                     derivations=[dict(row=r,hard=True,grammar=phrase['grammar'])]) for r in ordered]
    texture = arrangement(data,part,bar)
    if part in data['lines']:
        choices = [material]
    elif texture and (texture['pattern'] or texture['role']=='silent') and part not in data['rhythms']:
        choices = [pattern(data, texture, bar)]
    elif 'track' in data and part not in data['rhythms']:
        start, end = boundary(data, bar), boundary(data, bar + 1)
        choices = [[event_data(Note(duration=b-a)) for a,b in suspension_spans(data, part) if start <= a < end]]
    else:
        duration = bar_size(data, bar)
        choices = (rhythm_options(data,part,bar) if part in data['rhythms']
                   else [[event_data(Note(duration=duration))]])
        if data['version'] >= 3:
            choices = [row for row in choices if sum(q(e['duration']) for e in row) == duration]
    decorations = list(derivations(data, part, bar))
    if part not in data['lines'] and part not in data['rhythms']:
        hard = next((rows for entry, rows in decorations if entry['hard']), None)
        if hard:
            choices = [[dict(event_data(Note(duration=d)), rest=role == 'R') for role, d in r['events']] for r in hard]
    options = [dict(items=row, derivations=[]) for row in choices]
    for entry, rows in decorations:
        if not rows:
            continue
        ordered = _weighted(rows, [q(row['probability']) for row in rows], rng)
        new = []
        for option in options:
            matches = [r for r in ordered if [(q(d), role == 'R') for role, d in r['events']] == shape(option['items'])]
            if not entry['hard']:
                matches = matches[:1] or [None]
            for row in matches:
                extra = [] if row is None else [dict(row=row, hard=entry['hard'], grammar=entry['grammar'])]
                new.append(dict(items=option['items'], derivations=option['derivations'] + extra,
                                rank=ordered.index(row) if row else len(ordered)))
        options = sorted(new, key=lambda x: x['rank'])
    return list({c.digest(x): x for x in options}.values())


@dataclass(frozen=True)
class Problem:
    plan: Plan
    rhythm: dict
    harmony: dict
    links: list


def _length_score(option, counts):
    lengths = []
    n = 0
    for event in option['items']:
        if not event['rest']:
            n += 1
        elif n:
            lengths.append(n)
            n = 0
    if n:
        lengths.append(n)
    return Fraction(sum(counts.get(str(k), 0) for k in lengths), len(lengths) or 1)


_ALGORITHM = 'finite-domain-v2'


def _edit_options(data, part, bar, options, algorithm):
    start, end = boundary(data, bar), boundary(data, bar + 1)
    old = data['edit']['score']['voices'][data['names'].index(part)]
    row = [(a, b, e) for a, b, e in c._time_voice(old) if start <= a < end]
    original = shape(e for _, _, e in row)
    if algorithm == 'finite-domain-v1':
        if any(w['part'] == part and 'duration' in w['fields'] and q(w['start']) < end and q(w['end']) > start
               for w in data['edit']['windows']):
            return options
        return [o for o in options if shape(o['items']) == original]
    fields = [edit_fields(data, part, a, b) for a, b, _ in row]
    retime = any('duration' in allowed for allowed in fields)

    def matches(items):
        candidate = shape(items)
        if len(candidate) != len(original) or any(x[0] != y[0] for x, y in zip(candidate, original)):
            return retime
        return all(r == rest or {'pitch', 'rest'} <= allowed
                   for (_, r), (_, rest), allowed in zip(candidate, original, fields))

    return [o for o in options if matches(o['items'])]


def compile_plan(plan, *, seed=0):
    return _compile_plan(plan, seed, _ALGORITHM)


def _compile_plan(plan, seed, algorithm):
    if algorithm not in ('finite-domain-v1', _ALGORITHM):
        raise ValueError('unsupported generator algorithm')
    data = plan.data
    rng = Random(seed)
    rhythm, harmony, links = {}, {}, []
    material = {p: _bars(data, p) for p in data['names']}
    for bar, span in enumerate(track(data)):
        values = list(span['choices'])
        for rule in data['controls']:
            if rule['kind'] == 'harmony_at':
                for b, symbol in zip(rule['bars'], rule['values']):
                    if b == bar:
                        values = [v for v in values if v == symbol]
        if data['edit']:
            if not any('harmony' in x['fields'] and q(x['start']) <= q(span['start']) and q(span['end']) <= q(x['end'])
                       for x in data['edit']['windows']):
                values = [v for v in values if v == data['edit']['harmony'][bar]]
        harmony[f'h:{bar}'] = values
    for bar in range(data['bars']):
        for p in data['names']:
            key = f'r:{p}:{bar}'
            options = _options(data, p, bar, material[p][bar], rng)
            if data['edit'] and p not in data['lines'] and not any(
                    x['part']==p and bar in section_bars(data,x['section']) for x in data.get('phrases',[])):
                options = _edit_options(data, p, bar, options, algorithm)
            if data['version'] >= 2 and data['enabled']:
                lengths = data['model'].get('conditional', {}).get('length', {})
                options.sort(key=lambda opt: _length_score(opt, lengths), reverse=True)
            rhythm[key] = options
    for link in data['shares']:
        if data['version'] >= 2 and any(
                sum(q(item['duration']) for item in opt['items']) != bar_size(data, j)
                for p in (link['part'], link['target_part']) for j in range(data['bars'])
                for opt in rhythm[f'r:{p}:{j}']):
            continue
        if any((e['part'],e['section']) in ((link['part'],link['source']),(link['target_part'],link['target']))
               for e in data.get('phrases',[])):
            continue
        for i, j in zip(section_bars(data, link['source']), section_bars(data, link['target'])):
            links.append((f"r:{link['part']}:{i}", f"r:{link['target_part']}:{j}", link))
    return Problem(plan, rhythm, harmony, links)


def _path_rules(data):
    if not data.get('media', {}).get('check_players'):
        return []
    from .generator_timeline import _change_pairs
    pairs = list(_change_pairs(data))
    rule = dict(scope='media_path', propagation=True, checker='ensemble.path_playability',
                reads=['onset', 'duration', 'rest', 'performance', 'media'])
    return [dict(rule, id='path_playability', version=4, lean='path_playability_checked')] + [
        dict(rule, id='path_' + name, version=1, lean=f'path_{name}_checked',
             parts=[data['names'][i], data['names'][j]], change_ms=ms)
        for name, i, j, ms in pairs] + [
        dict(rule,id=f'path_workload_{i}',version=1,lean=f'path_workload_{i}_checked',
             player=player,parameters=parameters)
        for i,(player,parameters) in enumerate(data.get('workloads',{}).items())]


def _rules(data):
    return [dict(id=r['id'], version=1, scope='whole_score', propagation=c._parallel_weight(r) is None,
                 checker='verify', lean='pair_checked', reads=['pitch', 'onset', 'duration']) for r in parallel_rules(data)] + [
        dict(r, scope=r['section'] or 'whole_score', propagation=r['severity'] == 'hard',
             checker='verify_plan', lean=f'rule_{i}_checked', reads=['pitch', 'onset', 'duration'])
        for i, r in enumerate(formal_rules(data))] + [
        dict(id=x['kind'], version=1, scope=x.get('part', 'bars'), propagation=True, checker='verify_plan')
        for x in data['controls'] if x['kind'] != 'part_downbeat'] + [
        dict(id=name, version=1, scope=part, propagation=True, checker='verify_plan', lean=name + '_checked',
             reads=['pitch', 'onset', 'rest', 'harmony', 'part_meters'])
        for name, part, _, _ in part_downbeats(data)] + [
        dict(id='fingering:' + player, version=1, scope=player, propagation=True,
             checker='string_fingering', lean=f'fingering_{i}_checked', reads=['pitch', 'onset', 'duration', 'performance'])
        for i, player in enumerate(data.get('fingerings', {}))] + [
        dict(id=f'suspension_{i}_{data["names"].index(part)}', version=1, scope=part, propagation=True,
             checker='generator_harmony.harmony_constraints', lean=f'suspension_{i}_{data["names"].index(part)}_checked',
             reads=['pitch', 'onset', 'duration', 'harmony', 'rest'])
        for i, part in suspension_slots(data).items()] + [
        dict(id='section_cadence:' + name, version=1, scope=name, propagation=True,
             checker='generator_structure.check_section_cadences', lean=f'section_cadence_{i}_checked',
             reads=['pitch', 'onset', 'duration', 'harmony'])
        for i, name in enumerate(data.get('section_cadences', {}))] + [
        dict(id='workload:' + player, version=1, scope=player, propagation=True,
             checker='ensemble.workloads', lean=f'workload_{i}_checked', reads=['onset', 'duration', 'rest', 'performance'])
        for i, player in enumerate(data.get('workloads', {}))] + [
        dict(id='lyrics:' + part, version=1, scope=part, propagation=True,
             checker='verify_plan', lean=None, reads=['onset', 'rest', 'source'])
        for part in data.get('lyrics', {})] + _path_rules(data)


def _compile_joint(problem, d, dom, melody):
    downbeats = [boundary(d, i) for i in range(int(bool(d.get('pickup'))), d['bars'])]
    local_beats = defaultdict(set)
    for _, part, _, t in part_downbeats(d):
        local_beats[part].add(t)
    spans = track(d)
    suspensions = suspension_slots(d)
    harmonic = set(harmony_parts(d))
    starts = [q(span['start']) for span in spans]
    ends = [q(span['end']) for span in spans]
    chords = {f'h:{i}': {s:tones(d,i,s) for s in row['choices']} for i,row in enumerate(spans)}
    vertical = [(r, bounds(d,r)) for r in formal_rules(d) if r['kind']=='vertical' and r['severity']=='hard']
    constraints = defaultdict(list)
    overlaps = defaultdict(set)
    events, pitches, parts = {}, {}, defaultdict(list)
    for part in d['names']:
        cursor = Fraction(0)
        lo, hi = d['parts'][part]
        controls = {r['kind'] for r in d['controls'] if r.get('part') == part}
        for bar in range(d['bars']):
            key = f'r:{part}:{bar}'
            parts[part].append(key)
            for opt in dom[key]:
                t = cursor
                row = problem.rhythm[key][opt]
                notes = events[key,opt] = []
                for j,item in enumerate(row['items']):
                    start,t = t,t+q(item['duration'])
                    var = (key,opt,j)
                    notes.append((start,t,var))
                    if item['rest']:
                        pitches[var] = [None]
                    else:
                        values = [midi(item)] if 'pitch' in item else item.get('domain', range(lo,hi+1))
                        pitches[var] = [k for k in values if lo <= k <= hi]
                    rel = Relative(**item['relative']) if 'relative' in item else None
                    roles = [x['row']['events'][j][0] for x in row['derivations'] if x['hard']]
                    pcs = scale(local_key(d,start))
                    for i in range(bisect_right(ends,start), bisect_left(starts,t)):
                        a,b = starts[i],ends[i]
                        h = f'h:{i}'
                        beat = max(start, a)
                        index = bisect_left(downbeats, beat)
                        first = index < len(downbeats) and downbeats[index] < min(t, b)
                        onset = a <= start < b
                        down = ('downbeat' in controls and first) or (onset and start in local_beats[part])
                        root = 'root' in controls and (onset or first)
                        anchor = ('track' in d and start <= a and part in harmonic
                                  and not (start < a and suspensions.get(i) == part))
                        need = down or anchor or onset and 'C' in roles
                        def fits(k,s,m=chords[h],root=root,need=need,onset=onset,r=rel,pcs=pcs,
                                 scale_only='scale' in controls or 'S' in roles, down=down, first=first):
                            if k is None:
                                return not down and not (root and first) and not d.get('chorale')
                            chord = m[s]
                            if need and k%12 not in chord or root and k%12 != chord[0]:
                                return False
                            if scale_only and k%12 not in pcs:
                                return False
                            if onset and r and r.reference != 'previous':
                                return r.matches(k, pcs if r.reference == 'degree' else chord)
                            return True
                        valid = {s:frozenset(k for k in pitches[var] if fits(k,s)) for s in chords[h]}
                        constraints[key,opt,h].append((var,valid))
                        overlaps[key].add(i)
            if dom[key]:
                cursor = t
    active = {}
    for key,indices in overlaps.items():
        slots = [f'h:{i}' for i in sorted(indices)]
        if not vertical and key not in melody and len(slots) == 1 and all(
                pitches[v] and all(keys.issuperset(pitches[v]) for keys in valid.values())
                for opt in dom[key] for v,valid in constraints[key,opt,slots[0]]):
            continue
        active[key] = slots
    return events, pitches, parts, constraints, active, vertical


def _joint(compiled, dom, record, harmony_domains, melody):
    events, initial, parts, constraints, active, vertical = compiled
    pitches = initial.copy()
    harmony = harmony_domains.copy()
    for key,values in melody.items():
        for opt in dom[key]:
            var = key,opt,0
            pitches[var] = [v for v in initial[var] if v in values]

    def narrow(mapping,key,keep,**why):
        removed = [k for k in mapping[key] if k not in keep]
        if not removed:
            return False
        mapping[key] = [k for k in mapping[key] if k in keep]
        record['deletions'].append(dict(rule='temporal_support',node=record['nodes'],phase='rhythm',
                                          variable=str(key),removed=removed,**why))
        return True

    changed = True
    while changed and all(dom.values()) and all(harmony.values()):
        changed = False
        for key,opts in dom.items():
            for h in active.get(key, ()):
                values = harmony[h]
                support = set()
                for opt in opts:
                    checks = constraints[key,opt,h]
                    allowed = [s for s in values if all(not valid[s].isdisjoint(pitches[v]) for v,valid in checks)]
                    support.update(allowed)
                    for var,valid in checks:
                        keep = frozenset().union(*(valid[s] for s in allowed))
                        if keep.issuperset(pitches[var]):
                            continue
                        start,stop,_ = events[key,opt][var[-1]]
                        changed |= narrow(pitches,var,keep,harmony=h,start=pair(start),end=pair(stop),support=allowed)
                changed |= narrow(harmony,h,support,rhythm=key)
        for rule,(a,b) in vertical:
            for j,p in enumerate(rule['parts']):
                for key in parts[p]:
                    for opt in dom[key]:
                        for t,u,v in events[key,opt]:
                            if u <= a or b <= t or None in pitches[v]:
                                continue
                            for other in parts[rule['parts'][1-j]]:
                                def supported(k):
                                    for o in dom[other]:
                                        overlaps = [w for x,y,w in events[other,o] if max(t,x,a)<min(u,y,b)]
                                        def ok(n):
                                            if n is None:
                                                return True
                                            delta = n-k if j else k-n
                                            return (delta%12 if rule['modulo_octave'] else delta) in rule['allowed']
                                        if all(any(ok(n) for n in pitches[w]) for w in overlaps):
                                            return True
                                    return False
                                keep = [k for k in pitches[v] if supported(k)]
                                changed |= narrow(pitches,v,keep,start=pair(t),end=pair(u),other=other,formal=rule['id'])
        for key,opts in dom.items():
            changed |= narrow(dom,key,[o for o in opts if all(pitches[v] for _,_,v in events[key,o])])
    return harmony,pitches


class _Network:
    def __init__(self, problem, choices, record):
        self.data = d = problem.plan.data
        self.record = record
        self.rules, self.by_var, self.hints = [], defaultdict(list), defaultdict(list)
        self.domains = deepcopy(problem.harmony)
        self.position = {f'h:{i}': (q(x['start']), -1) for i,x in enumerate(track(d))}
        self.events, self.lines, self.rows = {}, {}, {}
        self.chords = {f'h:{i}': {s: tones(d,i,s) for s in span['choices']} for i,span in enumerate(track(d))}
        old = {}
        if d['edit']:
            for line in d['edit']['score']['voices']:
                for a, b, e in c._time_voice(line):
                    old[e['id']] = (a, b, e)
        transitions = defaultdict(list)
        for vi, p in enumerate(d['names']):
            self.lines[p] = []
            prev = None
            t = Fraction(0)
            lo, hi = d['parts'][p]
            for i in range(d['bars']):
                rk = f'r:{p}:{i}'
                option = problem.rhythm[rk][choices[rk][0]]
                row = self.rows[rk] = []
                for j, item in enumerate(option['items']):
                    eid = item['id'] or f'g:{p}:{i}:{j}'
                    var = 'p:' + eid
                    if var in self.events:
                        raise ValueError('duplicate event identity ' + eid)
                    start, t = t, t + q(item['duration'])
                    self.events[var] = dict(id=eid, part=p, bar=bar_at(d, start), item=item, onset=pair(start), end=pair(t))
                    self.position[var] = (start, vi)
                    row.append(var)
                    self.lines[p].append(var)
                    if item['rest']:
                        prev = None
                        continue
                    values = [midi(item)] if 'pitch' in item else list(item.get('domain', range(lo, hi + 1)))
                    self.domains[var] = values
                    self.add('range', [var], lambda k, a=lo, b=hi: a <= k <= b)
                    if eid in old:
                        a, b, e = old[eid]
                        if 'pitch' in d['locks'].get(p, []) or not any(
                                x['part'] == p and 'pitch' in x['fields'] and q(x['start']) <= min(a, start)
                                and max(b, t) <= q(x['end']) for x in d['edit']['windows']):
                            self.add('edit_lock', [var], lambda k, fixed=midi(e): k == fixed)
                    if prev:
                        transitions[start].append((prev, var))
                    prev = var
                self.roles(option, row)
            self.constraints(p)
        timelines = {p: [(q(self.events[x]['onset']), q(self.events[x]['end']), x if x in self.domains else None)
                         for x in line] for p,line in self.lines.items()}
        self.path_conflicts = []
        if d.get('media', {}).get('check_players'):
            from .ensemble import path_playability, performance_times
            checks = path_playability(d, timelines, performance_times(d, timelines))
            self.path_conflicts = [row for row in checks if not row['valid']]
        if 'fingerings' in d:
            from .string_fingering import playable_pitches
            for player, settings in d['fingerings'].items():
                pitches = playable_pitches(settings)
                for part, entry in d['ensemble'].items():
                    if entry['player'] == player:
                        for _, _, var in timelines[part]:
                            if var is not None:
                                self.add('fingering:' + player, [var], pitches.__contains__)
        if any(r['kind'] == 'part_downbeat' for r in d['controls']):
            onsets = {p: {a: var for a, _, var in timelines[p]} for p in d['part_meters']}
            for name, part, _, t in part_downbeats(d):
                var = onsets[part].get(t)
                h = f'h:{slot(d, t)}'
                if var is None:
                    self.add(name, [], lambda: False)
                else:
                    self.add(name, [var, h], lambda k, s, m=self.chords[h]: k % 12 in m[s])
        for rule in harmony_constraints(d, timelines):
            self.add(*rule)
        for rule in section_cadence_constraints(d, timelines):
            self.add(*rule)
        for rule in structural(d,timelines):
            self.add(*rule)
        for rule in counterpoint(d,timelines,self.pitch):
            self.add(*rule)
        for link in d['shares']:
            left = section_events(d, timelines[link['part']], link['source'])
            right = section_events(d, timelines[link['target_part']], link['target'])
            fields = set(link['fields'])
            if not left or len(left) != len(right):
                self.add('return', [], lambda: False)
                continue
            for (a,b,x), (t,u,y) in zip(left, right, strict=True):
                if bool(x) != bool(y) or fields & {'theme','rhythm'} and b-a != u-t:
                    self.add('return', [], lambda: False)
                elif x and fields & {'theme','pitch'}:
                    self.add('return', [x, y], lambda k, l, n=link['transpose']: k + n == l)
        self.sections = {}
        if record['order'] == 'segmented':
            sections = _section_map(d)
            self.sections = {f'h:{i}': sections[bar_at(d, q(x['start']))] for i,x in enumerate(track(d))}
            self.sections.update({var: sections[e['bar']] for var, e in self.events.items()})
        self.transitions = []
        self.formal, self.soft, self.locations = [], defaultdict(list), {}
        self.tables = {}
        if formal_rules(d):
            self.install_rules()
        if parallels := parallel_rules(d):
            for onset, edges in transitions.items():
                for (a, x), (b, y) in combinations(edges, 2):
                    keys = self.spelling_inputs([a,b,x,y])
                    self.transitions.append((onset, keys))
                    if c._parallel_weight(parallels[0]) is None:
                        self.add('parallel-perfect', keys, lambda *ks, names=keys: not self.parallel(names, ks))

    def spelling_inputs(self,names):
        names = list(names)
        if 'track' not in self.data:
            return names
        return names+[f'h:{slot(self.data,q(self.events[x]["onset"]))}' for x in names]

    def install_rules(self):
        lines = {p: [(q(self.events[x]['onset']), q(self.events[x]['end']), x if x in self.domains else None)
                     for x in line] for p, line in self.lines.items()}
        for rule in formal_rules(self.data):
            for onset, names in instances(self.data, rule, lines):
                def test(*keys, r=rule, variables=names):
                    symbols = keys[len(variables):] or [None]*len(variables)
                    return accepts(r, [self.pitch(n,k,s) for n,k,s in zip(variables,keys,symbols)])
                events = [self.events[x]['id'] for x in names]
                if rule['kind']=='leap-recovery':
                    names = self.spelling_inputs(names)
                self.formal.append((rule['id'], pair(onset), events, names, test))
                if rule['severity'] == 'hard':
                    if rule['kind'] == 'sonority':
                        self.tables[len(self.rules)] = rule
                    self.locations[len(self.rules)] = dict(start=pair(onset), events=events, parts=rule['parts'])
                    self.add(rule['id'], names, test)
                else:
                    for var in names:
                        self.soft[var].append((names, test, q(rule['weight'])))

    def check_predictions(self, domains, evidence):
        expected = [(r, start, ids, test(*(domains[x][0] for x in names)))
                    for r, start, ids, names, test in self.formal]
        actual = [(row['rule']['id'], check['start'], check['events'], check['valid'])
                  for row in evidence.get('formal_rules', []) for check in row['checks']]
        if actual != expected:
            raise ValueError('search and full score formal evidence disagree')

    def add(self, kind, names, predicate):
        if not names:
            return self.add(kind,['h:0'],lambda _: predicate())
        if len(names) != len(set(names)):
            unique = list(dict.fromkeys(names))
            return self.add(kind, unique, lambda *xs: predicate(*(xs[unique.index(n)] for n in names)))
        for name in names:
            self.by_var[name].append(len(self.rules))
        self.rules.append((kind, names, predicate))

    def pitch(self, var, key, symbol=None):
        event = self.events[var]
        if 'pitch' in event['item']:
            return event['item']['pitch']
        local = local_key(self.data,q(event['onset']))
        if symbol and 'track' in self.data:
            return spelled(analyze(local,symbol),key)
        return spell(local,key)

    def parallel(self, names, keys):
        symbols = keys[4:] or [None]*4
        return c._parallel_quality(*(self.pitch(n,k,s) for n,k,s in zip(names,keys,symbols)))

    def constraints(self, p):
        data = self.data
        notes = [var for var in self.lines[p] if var in self.domains]
        previous = None
        for var in notes:
            e = self.events[var]
            h = f"h:{slot(data,q(e['onset']))}"
            pcs = scale(local_key(data,q(e['onset'])))
            if 'relative' in e['item']:
                rel = Relative(**e['item']['relative'])
                if rel.reference == 'degree':
                    self.add('degree', [var], lambda k, r=rel, p=pcs: r.matches(k, p))
                elif rel.reference == 'chord':
                    self.add('chord', [var, h], lambda k, s, r=rel, m=self.chords[h]: r.matches(k, m[s]))
                elif previous:
                    self.add('previous', [previous, var], lambda a, b, x=rel.direction * rel.value: b - a == x)
                else:
                    self.add('previous', [var], lambda _: False)
            previous = var
            for rule in data['controls']:
                if rule.get('part') != p:
                    continue
                kind = rule['kind']
                if kind == 'scale':
                    self.add(kind, [var], lambda k,a=pcs: k % 12 in a)
                if kind == 'final' and var == notes[-1]:
                    self.add(kind, [var], lambda k,n=rule['degree'],a=pcs: k % 12 == a[n-1])
                if kind == 'root':
                    self.add(kind, [var,h], lambda k,s,m=self.chords[h]: k%12 == m[s][0])
                if kind == 'downbeat' and beat_at(data, q(e['onset'])) == 0:
                    self.add(kind, [var,h], lambda k,s,m=self.chords[h]: k%12 in m[s])

    def roles(self, option, row):
        for derivation in option['derivations']:
            cfg = derivation['grammar']
            for i, (role, _) in enumerate(derivation['row']['events']):
                if role in ('R', 'X'):
                    continue
                var = row[i]
                onset = q(self.events[var]['onset'])
                harmony = f'h:{slot(self.data,onset)}'
                pcs = scale(local_key(self.data,onset))
                target = next((x for x in row[i + 1:] if x in self.domains), None)
                if role == 'A':
                    names = [var, target]
                    def test(k, t, g=cfg):
                        return role_ok('A', k, t, [], [], g)
                else:
                    names = [var, harmony]
                    def test(k,h,g=cfg,r=role,m=self.chords[harmony],a=pcs):
                        return role_ok(r,k,None,m[h],a,g)
                if derivation['hard']:
                    self.add('grammar-' + role, names, test)
                else:
                    self.hints[var].append((names[1], test))

    def ordered_values(self, var, domains, rng):
        values = list(domains[var])
        if var.startswith('h:'):
            previous = domains.get(f'h:{int(var[2:]) - 1}', [])
            return _weighted(values, [1 if previous == [h] else 4 for h in values], rng)
        event = self.events[var]
        line = self.lines[event['part']]
        index = line.index(var)
        neighbors = [domains[line[i]][0] for i in (index - 1, index + 1)
                     if 0 <= i < len(line) and len(domains.get(line[i], [])) == 1]
        t = q(event['onset'])
        h = f'h:{slot(self.data,t)}'
        harmony = domains[h]
        chord = self.chords[h][harmony[0]] if len(harmony) == 1 else []
        pcs = scale(local_key(self.data,t))
        model = self.data['model'] if self.data['enabled'] else None
        stats = model.get('conditional') if model else None
        beat = beat_at(self.data, t)
        previous = domains.get(line[index-1],[]) if index else []
        start,end = (section_bars(self.data,section_at(self.data,event['bar'])).start,
                     section_bars(self.data,section_at(self.data,event['bar'])).stop)

        def weight(k):
            pc = k % 12
            value = 2 if pc in pcs else 1
            if pc in chord and beat == 0:
                value *= 2
            for other in neighbors:
                distance = abs(k - other)
                value *= 0.02 if distance == 0 else 1 / (1 + max(0, distance - 2)) ** 1.5
            if model:
                value *= model['counts'].get(str(pc), 0) + model['smoothing']
            if stats:
                value *= 1+stats['beat'].get(f'{beat}:{pc}',0)
                if len(harmony)==1:
                    s = harmony[0]
                    value *= 1+stats['chord'].get(f'{s}:{pc}',0)
                    value *= (1+stats['chord_beat'].get(f'{s}:{beat}:{pc}',0))**3
                if t == boundary(self.data, start) or not previous:
                    value *= 1+stats['opening'].get(str(pc),0)
                elif len(previous)==1:
                    delta = k-previous[0]
                    value *= 1+stats['transition'].get(f'{previous[0]%12}:{delta}',0)
                    value *= 1+stats['interval'].get(str(delta),0)
                if q(event['end']) == boundary(self.data, end) or index+1<len(line) and line[index+1] not in domains:
                    value *= 1+stats['ending'].get(str(pc),0)
            return value

        if model or len(line) > 1 and 'domain' not in event['item']:
            values = _weighted(values, [weight(k) for k in values], rng)
        for other, test in self.hints[var]:
            values.sort(key=lambda k: not any(test(k, v) for v in domains[other]))
        ready = [(names, test, w) for names, test, w in self.soft.get(var, ())
                 if all(n == var or len(domains[n]) == 1 for n in names)]
        if ready:
            values.sort(key=lambda k: sum(w for names, test, w in ready
                                         if not test(*(k if n == var else domains[n][0] for n in names))))
        return values

    def propagate(self, domains, changed):
        queue = deque(range(len(self.rules)) if changed is None else self.by_var[changed])
        while queue:
            index = queue.popleft()
            kind, names, predicate = self.rules[index]
            support = None
            if index in self.tables:
                table = self.tables[index]
                modulus = table['modulo_octave']
                keys = {n: {k: k % 12 if modulus else k for k in domains[n]} for n in names}
                options = [set(keys[n].values()) for n in names]
                rows = [row for row in table['allowed'] if all(k in opts for k, opts in zip(row, options))]
                support = {n: {row[i] for row in rows} for i, n in enumerate(names)}
            elif len(names) > 2 and sum(len(domains[n]) > 1 for n in names) > 1:
                continue
            for name in names:
                values = domains[name]
                if support is not None:
                    kept = [v for v in values if keys[name][v] in support[name]]
                elif len(names) == 1:
                    kept = [v for v in values if predicate(v)]
                elif len(names) == 2 and names[0] != names[1]:
                    left, right = names
                    if name == left:
                        kept = [v for v in values if any(predicate(v, w) for w in domains[right])]
                    else:
                        kept = [v for v in values if any(predicate(w, v) for w in domains[left])]
                else:
                    kept = []
                    for value in values:
                        args = [[value] if k == name else domains[k] for k in names]
                        if any(predicate(*xs) for xs in product(*args)):
                            kept.append(value)
                if len(kept) == len(values):
                    continue
                rejected = [x for x in values if x not in kept]
                reason = dict(rule=kind, variable=name, removed=rejected,
                              premises={x: domains[x] for x in names if x != name}, locks=self.data['locks'])
                reason.update(self.locations.get(index, {}))
                if kind == 'parallel-perfect' and 'track' not in self.data:
                    keys = [rejected[0] if x == name else domains[x][0] for x in names]
                    reason.update(start=self.events[names[-1]]['onset'], events=[self.events[x]['id'] for x in names],
                                  parts=[self.events[x]['part'] for x in names[:2]], quality=self.parallel(names, keys),
                                  fixed=[x for x in names if 'pitch' in self.events[x]['item']])
                self.record['deletions'].append(reason)
                domains[name] = kept
                if not kept:
                    return False
                queue.extend(self.by_var[name])
        return all(domains.values())

    def failed_rules(self, domains):
        return self.path_conflicts + [dict(kind=kind, variables=names) for kind, names, test in self.rules
                if not test(*(domains[n][0] for n in names))]

    def realize(self, domains):
        voices = []
        harmony = [domains[f'h:{i}'][0] for i in range(len(self.chords))]
        for part, line in self.lines.items():
            lyrics = {q(row['onset']): row['text'] for row in self.data.get('lyrics', {}).get(part, [])}
            events = []
            for x in line:
                e = self.events[x]
                item = e['item']
                i = slot(self.data,q(e['onset']))
                pitch = None if item['rest'] else self.pitch(x,domains[x][0],harmony[i])
                if 'fixed' in item:
                    event = deepcopy(item['fixed'])
                else:
                    event = dict(id=e['id'], pitch=None if pitch is None else pitch.copy(), duration=item['duration'].copy())
                if lyrics and pitch is not None and 'fixed' not in item and q(e['onset']) in lyrics:
                    event['source'] = dict(syllable=lyrics[q(e['onset'])])
                events.append(event)
            voices.append(events)
        score = dict(version=1, voices=voices)
        hits = []
        for onset, keys in self.transitions:
            quality = self.parallel(keys, [domains[x][0] for x in keys])
            if quality:
                hits.append((onset, tuple(self.events[x]['id'] for x in keys[:4]), quality))
        return score, harmony, hits


def check_assignment(plan, record, assignment, mapping, score, harmony):
    problem = _compile_plan(plan, record['seed'], record['algorithm'])
    if c.digest([problem.rhythm, problem.harmony]) != c.digest([record['rhythm'], record['harmony']]):
        raise ValueError('stale compiled generator domains')
    choices = {}
    for key, options in problem.rhythm.items():
        index = assignment.get(key)
        if type(index) is not int or index not in range(len(options)):
            raise ValueError('invalid rhythm assignment')
        choices[key] = [index]
    net = _Network(problem, choices, record)
    if set(assignment) != choices.keys() | net.domains.keys() or any(
            assignment[k] not in values for k, values in net.domains.items()):
        raise ValueError('invalid generator assignment')
    domains = {k: [assignment[k]] for k in net.domains}
    if plan.data['version'] >= 2 and net.failed_rules(domains):
        raise ValueError('generator assignment reconstruction violates selected hard constraint')
    actual, labels, _ = net.realize(domains)
    if actual != score or labels != harmony or c.digest(net.events) != c.digest(mapping):
        raise ValueError('generator assignment reconstruction mismatch')


@dataclass
class Realization:
    score: dict
    harmony: list
    evidence: dict
    mapping: dict
    assignment: dict

    @property
    def cost(self):
        return q(self.evidence['exact_cost'])

    @property
    def objective(self):
        return tuple(q(x) for x in self.evidence.get('objective',[self.evidence['exact_cost']]))


@dataclass
class Result:
    plan: Plan
    candidates: list[Realization]
    record: dict
    metrics: dict
    checkpoint: dict | None = None

    @property
    def feasible(self) -> bool:
        return bool(self.candidates)

    @property
    def best_explored(self) -> list[Realization]:
        best = min((r.objective for r in self.candidates), default=None)
        return [r for r in self.candidates if r.objective == best]

    def select(self, candidate: Realization) -> Selection:
        if candidate not in self.candidates:
            raise ValueError('unknown candidate')
        return Selection(self, candidate)


@dataclass
class Selection:
    result: Result
    candidate: Realization

    def reopen(self, *, part, beats, fields):
        plan = self.result.plan
        parent = self.candidate
        edit = dict(score=parent.score, harmony=parent.harmony, rules=plan.data['rules'],
                    parent=getattr(parent, '_identity', c.digest([parent.score, parent.harmony])),
                    version_id=getattr(parent, '_version', None), windows=[])
        return reopen(plan._update(edit=edit), part=part, beats=beats, fields=fields)

    def swap_parts(self, left, right, *, beats):
        plan = self.reopen(part=left, beats=beats, fields=['rhythm'])
        plan = reopen(plan, part=right, beats=beats, fields=['rhythm'])
        plan._check_rhythm_parts((left, right), 2, beats)
        data = plan.data
        start, stop = map(q, beats)
        original = data['lines']
        lines = original.copy()
        for source, target in ((left, right), (right, left)):
            src = data['edit']['score']['voices'][data['names'].index(source)]
            dst = data['edit']['score']['voices'][data['names'].index(target)]
            prefix, middle, suffix = [], [], []
            for (a, b, item), event in zip(c._time_voice(original[target]), dst, strict=True):
                if b <= start or a >= stop:
                    (prefix if b <= start else suffix).append(dict(item, id=event['id']))
            for (a, _, event), item in zip(c._time_voice(src), original[source], strict=True):
                if not start <= a < stop:
                    continue
                origin = dict(source=event['id'], part=source, target=target, onset=pair(a),
                              parent=data['edit']['parent'], operation='swap_parts')
                moved = dict(id='swap:' + c.digest(origin), duration=event['duration'],
                             rest=event['pitch'] is None, origin=[*item['origin'], origin])
                if not moved['rest']:
                    moved['pitch'] = event['pitch']
                middle.append(moved)
            lines[target] = prefix + middle + suffix
        return plan._update(lines=lines)

    def commit(self, project=None):
        plan, chosen = self.result.plan, self.candidate
        data = plan.data
        evidence = verify_plan(plan, chosen.score, chosen.harmony)
        if evidence != chosen.evidence or evidence['status'] != 'passed':
            raise ValueError('candidate evidence mismatch')
        check_assignment(plan, self.result.record, chosen.assignment, chosen.mapping, chosen.score, chosen.harmony)
        frozen = dict(version=1, plan=data, harmony=chosen.harmony, record=self.result.record,
                      mapping=chosen.mapping, assignment=chosen.assignment, evidence=evidence)
        spec = c.empty_spec(rules=parallel_rules(data) + [dict(id='meter', value=data['meter']), dict(id='tempo', value=data['bpm'])],
                            generator=frozen)
        if 'orchestra' in data or 'ensemble' in data:
            spec['instruments'] = instruments(data)
        if project is None:
            if data['edit']:
                raise ValueError('missing parent project')
            project = c.new_project('Generator', chosen.score, spec)
        else:
            parent = c.current(project)
            if not data['edit'] or parent['score'] != data['edit']['score'] or parent['spec']['generator']['harmony'] != data['edit']['harmony']:
                raise ValueError('stale parent')
            expected = data['edit'].get('version_id')
            if expected and parent['version_id'] != expected:
                raise ValueError('stale parent version')
            if data['edit']['parent'] != parent['spec']['generator']['identity']:
                raise ValueError('stale parent identity')
            c.append_version(project, chosen.score, spec, dict(kind='generator_revision'), parent['version_id'])
        version = c.current(project)
        identity = c.digest([version['version_id'], frozen])
        version['spec']['generator']['identity'] = identity
        version['spec_sha256'] = c.digest(version['spec'])
        self.candidate._identity = identity
        self.candidate._version = version['version_id']
        return project


def restore_selection(project):
    from .generator_proof import replay_generator

    selected = c.current(project)
    versions = project['versions']
    ids = [version['version_id'] for version in versions]
    if len(ids)!=len(set(ids)):
        raise ValueError('duplicate project version')
    seen = set()
    version = selected
    while True:
        if version['version_id'] in seen:
            raise ValueError('cyclic project parent')
        seen.add(version['version_id'])
        parent_id = version['parent']
        parent = c.current(project,parent_id) if parent_id is not None else None
        replay_generator(version,parent)
        if parent is None:
            break
        version = parent
    frozen = deepcopy(selected['spec']['generator'])
    candidate = Realization(deepcopy(selected['score']),frozen['harmony'],frozen['evidence'],
                            frozen['mapping'],frozen['assignment'])
    candidate._identity = frozen['identity']
    candidate._version = selected['version_id']
    result = Result(Plan.restore(frozen['plan']),[candidate],frozen['record'],{})
    return result.select(candidate)


def reopen(plan, *, part, beats, fields):
    data = plan.data
    if not data['edit']:
        raise ValueError('select a parent before reopening')
    plan._part(part)
    a, b = map(q, beats)
    if not 0 <= a < b <= boundary(data, data['bars']):
        raise ValueError('invalid writable range')
    fields = set(fields)
    if 'rhythm' in fields:
        fields = fields - {'rhythm'} | {'onset', 'duration', 'pitch', 'rest'}
    if not fields or fields - {'onset', 'duration', 'pitch', 'rest', 'harmony'}:
        raise ValueError('unknown writable field')
    data['edit']['windows'].append(dict(part=part, start=pair(a), end=pair(b), fields=sorted(fields)))
    return Plan.restore(data)


def _section_map(data):
    return [i for i, (_, length) in enumerate(data['sections']) for _ in range(length)]


def _boundary(net, domains, section, bar):
    beat = boundary(net.data, bar)
    adjacent = {}
    for var, event in net.events.items():
        if q(event['onset']) <= beat <= q(event['end']):
            adjacent[event['id']] = dict(part=event['part'], onset=event['onset'], end=event['end'],
                                         pitches=domains.get(var, [None]))
    pending = []
    for kind, names, _ in net.rules:
        if any(net.sections[var] < section for var in names) and any(len(domains[var]) > 1 for var in names):
            pending.append(dict(rule=kind, domains={var: domains[var] for var in names}))
    links = [link for link in net.data['shares'] if
             (section_bars(net.data, link['source']).start < bar) != (section_bars(net.data, link['target']).start < bar)]
    return dict(node=net.record['nodes'], section=net.data['sections'][section][0], beat=pair(beat),
                harmony=[domains[f'h:{i}'] for i,x in enumerate(track(net.data)) if q(x['start']) <= beat <= q(x['end'])], events=adjacent,
                pending=pending, shares=links)


def _choose(domains, position, order, sections):
    def priority(k):
        if order == 'segmented':
            return sections[k], len(domains[k]), position[k]
        if order == 'smallest_domain':
            return len(domains[k]), position[k]
        if order == 'harmony_first':
            return not k.startswith('h:'), position[k]
        if order == 'melody_first':
            return not k.startswith(('p:', 'm:')), position[k]
        return position[k], len(domains[k])
    return min((k for k, v in domains.items() if len(v) > 1), key=priority, default=None)


def _checkpoint(problem, record, stack, answers, rng):
    frames = [dict(network=net is not None, domains=list(dom.items()), change=change, choices=choices,
                   branch=branch) for net, dom, change, choices, branch in stack]
    state = dict(version=1, record=record, stack=frames, candidates=[vars(x) for x in answers],
                 links=problem.links, random=rng.getstate())
    return deepcopy(dict(state, checksum=c.digest(state)))


def _restore_search(checkpoint, problem, record, rng):
    state = deepcopy(checkpoint)
    checksum = state.pop('checksum', None)
    if state.get('version') != 1 or checksum != c.digest(state) or not state.get('stack'):
        raise ValueError('invalid checkpoint')
    saved = state['record']
    keys = ('algorithm', 'seed', 'order', 'propagation', 'plan_sha256', 'rhythm', 'harmony', 'rules')
    if (any(c.digest(saved[k]) != c.digest(record[k]) for k in keys)
            or c.digest(problem.links) != c.digest(state['links'])):
        raise ValueError('checkpoint problem or strategy mismatch')
    budget = {k: record[k] for k in ('max_nodes', 'max_solutions', 'timeout_ms')}
    record.update(saved)
    record.update(budget, stop=None, unexplored=[])
    version, random_state, gaussian = state['random']
    rng.setstate((version, tuple(random_state), gaussian))
    stack = []
    for frame in state['stack']:
        choices = frame['choices']
        net = _Network(problem, choices, record) if frame['network'] else None
        stack.append((net, dict(frame['domains']), frame['change'], choices, frame['branch']))
    answers = [Realization(**row) for row in state['candidates']]
    for row in answers:
        check_assignment(problem.plan, record, row.assignment, row.mapping, row.score, row.harmony)
        if row.evidence != verify_plan(problem.plan, row.score, row.harmony) or row.evidence['status'] != 'passed':
            raise ValueError('stale checkpoint candidate')
    return stack, answers


def solve(plan: Plan, *, seed: int = 0, order: str = 'smallest_domain', max_nodes: int = 50000,
          max_solutions: int | None = 4, suggest: Callable[[Mapping, str], Iterable] | None = None,
          timeout_ms: int | None = None, propagate: bool = True, resume: dict | None = None,
          save_state: bool = False, cancel: Callable[[], bool] | None = None,
          trace_memory: bool = True) -> Result:
    if suggest is not None and (save_state or resume is not None):
        raise ValueError('checkpoint requires a deterministic built-in strategy')
    if order not in ('smallest_domain', 'left_to_right', 'harmony_first', 'segmented', 'melody_first'):
        raise ValueError('invalid variable order')
    if max_nodes < 0 or max_solutions is not None and max_solutions < 1:
        raise ValueError('invalid budget')
    begin = perf_counter()
    owned = trace_memory and not tracemalloc.is_tracing()
    if owned:
        tracemalloc.start()
    try:
        problem = compile_plan(plan, seed=seed)
        d = plan.data
        rng = Random(seed)
        record = dict(algorithm=_ALGORITHM, seed=seed, order=order, max_nodes=max_nodes,
                      max_solutions=max_solutions, timeout_ms=timeout_ms, propagation=propagate,
                      plan_sha256=c.digest(d), rules=_rules(d), rhythm=problem.rhythm, harmony=problem.harmony,
                      branches=[], deletions=[], complete=[], unexplored=[], responses=[], nodes=0, stop=None)
        revision = RevisionChecker(plan) if d['edit'] else None
        metrics = dict(first_feasible_s=None, local_check_s=0)
        answers, seen = [], set()
        position = {f'r:{p}:{i}': (i, vi) for i in range(d['bars']) for vi, p in enumerate(d['names'])}
        rhythm = {k: list(range(len(opts))) for k, opts in problem.rhythm.items()}
        joint = propagate and any(len(v)>1 for v in rhythm.values())
        compiled_joint = None
        rhythm_sections = {}
        if order == 'segmented':
            bars = _section_map(d)
            rhythm_sections = {var: bars[bar] for var, (bar, _) in position.items()}
            starts = [section_bars(d, name).start for name, _ in d['sections']]
            record['section_boundaries'] = []
        initial = rhythm.copy()
        if order == 'harmony_first':
            initial.update(problem.harmony)
            position.update({f'h:{i}': (q(span['start']), -1) for i, span in enumerate(track(d))})
        if order == 'melody_first':
            for key, options in problem.rhythm.items():
                bar, vi = position[key]
                lo, hi = d['parts'][d['names'][vi]]
                if not options or any(not row['items'] or row['items'][0]['rest'] for row in options):
                    continue
                pitches = set()
                for row in options:
                    item = row['items'][0]
                    pitches.update([midi(item)] if 'pitch' in item else item.get('domain', range(lo, hi+1)))
                initial['m:' + key] = sorted(pitches)
                position['m:' + key] = bar, vi
        stack = [(None, initial, None, {}, None)]
        if resume is not None:
            stack, answers = _restore_search(resume, problem, record, rng)
            seen = {c.digest([x.score, x.harmony]) for x in answers}
        while stack:
            if cancel is not None and cancel():
                record['stop'] = 'cancelled'
                break
            if record['nodes'] >= max_nodes:
                record['stop'] = 'max_nodes'
                break
            if timeout_ms is not None and (perf_counter() - begin) * 1000 >= timeout_ms:
                record['stop'] = 'timeout'
                break
            if max_solutions is not None and len(answers) >= max_solutions:
                record['stop'] = 'max_solutions'
                break
            net, dom, change, choices, branch = stack.pop()
            record['nodes'] += 1
            if branch is not None:
                key, value = branch
                dom = {**dom, key: [value]}
                record['branches'].append(dict(node=record['nodes'], variable=key, value=value))
            if net is None:
                melody = {k[2:]: v for k, v in dom.items() if k.startswith('m:')}
                supported = {k: dom.get(k, v) for k, v in problem.harmony.items()}
                rows = {k: dom[k] for k in rhythm}
                if joint:
                    if compiled_joint is None:
                        compiled_joint = _compile_joint(problem, d, rhythm, melody)
                    supported, pitches = _joint(compiled_joint, rows, record, supported, melody)
                    if not all(supported.values()):
                        continue
                    dom.update(rows)
                    if order == 'harmony_first':
                        dom.update(supported)
                    for key in melody:
                        allowed = {k for o in rows[key] for k in pitches[key,o,0]}
                        dom['m:' + key] = [k for k in melody[key] if k in allowed]
                for left, right, link in problem.links:
                    if not propagate or not {'rhythm', 'theme'} & set(link['fields']):
                        continue
                    for source, target in ((left, right), (right, left)):
                        shapes = [shape(problem.rhythm[source][i]['items']) for i in dom[source]]
                        denied = [i for i in dom[target] if shape(problem.rhythm[target][i]['items']) not in shapes]
                        if denied:
                            record['deletions'].append(dict(rule='share', variable=target, removed=denied, source=source))
                            dom[target] = [i for i in dom[target] if i not in denied]
                if not all(dom.values()):
                    record['deletions'].append(dict(rule='empty_rhythm', variable=next(k for k in dom if not dom[k]), removed=[]))
                    continue
                if all(len(dom[k]) == 1 for k in rhythm):
                    choices = {k: dom[k] for k in rhythm}
                    net = _Network(problem, choices, record)
                    if net.path_conflicts:
                        record.setdefault('path_conflicts', []).append(dict(
                            node=record['nodes'], rhythm={k: v[0] for k, v in choices.items()},
                            locks=d['locks'], violations=net.path_conflicts))
                        if propagate:
                            continue
                    dom = {**net.domains, **supported}
                    if joint:
                        for key,row in net.rows.items():
                            for j,var in enumerate(row):
                                if var in dom:
                                    dom[var] = pitches[key,choices[key][0],j]
                    for key, values in melody.items():
                        first = net.rows[key][0]
                        dom[first] = [k for k in dom[first] if k in values]
                    change = None
            if net:
                if not all(dom.values()):
                    record['deletions'].append(dict(rule='empty_domain', variable=next(k for k in dom if not dom[k]), removed=[]))
                    continue
                if propagate and not net.propagate(dom, change):
                    continue
            sections = net.sections if net else rhythm_sections
            var = _choose(dom, net.position if net else position, order, sections)
            if net and order == 'segmented':
                previous = sections[change] if change else 0
                current = sections[var] if var else len(starts) - 1
                for section in range(previous + 1, current + 1):
                    record['section_boundaries'].append(_boundary(net, dom, section, starts[section]))
            if var:
                values = net.ordered_values(var, dom, rng) if net else list(dom[var])
                if suggest:
                    state = _readonly(dict(seed=seed, node=record['nodes'], domains=dom, context=d,
                                           assignment={k: v[0] for k, v in dom.items() if len(v) == 1}))
                    response = list(suggest(state, var))
                    first = []
                    for proposal in response:
                        v = proposal['value'] if isinstance(proposal, dict) else proposal
                        if v in values and v not in first:
                            first.append(v)
                    values = first + [v for v in values if v not in first]
                    record['responses'].append(dict(variable=var, response=response, order=values))
                for v in reversed(values):
                    stack.append((net, dom, var, choices, (var, v)))
                continue
            score, harmony, predicted = net.realize(dom)
            if revision:
                check = revision.check(score, harmony)
                metrics['local_check_s'] += check['elapsed']
                evidence = check['report']
                record['dependencies'] = check['dependencies']
            else:
                evidence = verify_plan(plan, score, harmony)
            net.check_predictions(dom, evidence)
            if parallels := parallel_rules(d):
                actual = [(q(x['start']), tuple(score['voices'][v][i]['id'] for v, i in zip(x['voices'] * 2, x['events'])),
                           tuple(x['quality'])) for x in evidence['parallels']]
                weight = c._parallel_weight(parallels[0])
                if sorted(actual) != sorted(predicted) or weight is not None and q(evidence['terms'][0]['exact_cost']) != weight * len(predicted):
                    raise ValueError('search and full score parallel evidence disagree')
            assignment = {k: v[0] for k, v in {**choices, **dom}.items()}
            failed = net.failed_rules(dom)
            record['complete'].append(dict(assignment=assignment, violations=evidence['violations'] or failed,
                                           cost=evidence['exact_cost'], score_sha256=c.digest(score)))
            if 'objective' in evidence:
                record['complete'][-1]['objective'] = evidence['objective']
            fingerprint = c.digest([score, harmony])
            if not failed and evidence['status'] == 'passed' and fingerprint not in seen:
                if not answers:
                    metrics['first_feasible_s'] = perf_counter() - begin
                answers.append(Realization(score, harmony, evidence, net.events, assignment))
                seen.add(fingerprint)
        record['unexplored'] = [dict(branch=b, fixed={k: v[0] for k, v in {**ch, **dom}.items() if len(v) == 1})
                                for _, dom, _, ch, b in stack]
        limited = 'fingerings' in d and any(
            issue.get('kind') == 'fingering' and issue.get('status') == 'budget_exhausted'
            for row in record['complete'] for issue in row['violations'])
        record['stop'] = record['stop'] or ('fingering_budget' if limited else 'exhausted')
        bounded = bool(stack) or limited
        record['status'] = ('budget_exhausted' if bounded else 'optimal_in_domain' if answers else 'infeasible_in_domain')
        record['evidence'] = 'python_bounded_search' if bounded else 'python_finite_search'
        counts = Counter()
        for deletion in record['deletions']:
            counts[deletion['rule']] += len(deletion['removed'])
        metrics.update(elapsed_s=perf_counter() - begin, nodes=record['nodes'], deleted=dict(counts),
                       complete=len(record['complete']), peak_bytes=tracemalloc.get_traced_memory()[1] if trace_memory else None,
                       budget_exhaustions=int(bounded))
        checkpoint = _checkpoint(problem, record, stack, answers, rng) if stack and save_state else None
        return Result(plan, answers, record, metrics, checkpoint)
    finally:
        if owned:
            tracemalloc.stop()


def candidate_function(plan, *, suggest=None):
    def candidate(request):
        result = solve(plan, seed=request['seed'], max_solutions=request['budget']['width'],
                       timeout_ms=request['budget']['timeout_ms'], suggest=suggest)
        if not result.feasible:
            raise RuntimeError('no complete candidate: ' + result.record['stop'])
        chosen = result.best_explored[0]
        return dict(patch=dict(score=chosen.score), search=result.record, evidence=chosen.evidence)
    return candidate
