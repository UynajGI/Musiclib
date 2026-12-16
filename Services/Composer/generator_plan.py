from __future__ import annotations

import json
import re
from collections import Counter
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import chain

from . import composer as c
from .generator_rules import validate_rules, weighted


def q(x):
    if isinstance(x, (tuple, list)):
        return c.rational(x)
    if isinstance(x, (int, str, Fraction)):
        return Fraction(x)
    raise ValueError('exact rational required')


def pair(x):
    x = q(x)
    return [x.numerator, x.denominator]


def scale(key):
    m = re.fullmatch(r'([A-G])([#b]*) (major|minor)', key)
    if not m:
        raise ValueError('expected tonic and major/minor')
    letter, alt, mode = m.groups()
    root = c._midi_pitch(dict(letter=letter, octave=4, alter=alt.count('#') - alt.count('b')))
    steps = (0, 2, 4, 5, 7, 9, 11) if mode == 'major' else (0, 2, 3, 5, 7, 8, 10)
    return [(root + d) % 12 for d in steps]


def spell(key, midi):
    pcs = scale(key)
    if midi % 12 not in pcs:
        return c._pitch_from_midi(midi)
    letters = 'CDEFGAB'
    letter = letters[(letters.index(key[0]) + pcs.index(midi % 12)) % 7]
    natural = c._midi_pitch(dict(letter=letter, alter=0, octave=-1))
    alter = (midi - natural + 6) % 12 - 6
    return dict(letter=letter, alter=alter, octave=(midi - natural - alter) // 12 - 1)


def triad(key, symbol):
    degree = ('I', 'II', 'III', 'IV', 'V', 'VI', 'VII').index(symbol.upper())
    pcs = scale(key)
    root, third, fifth = [pcs[(degree + i) % 7] for i in (0, 2, 4)]
    if key.endswith('minor') and symbol == 'V':
        third = (root + 4) % 12
    return [root, third, fifth]


@dataclass(frozen=True)
class Relative:
    reference: str
    value: int

    def __post_init__(self):
        if self.reference not in ('degree', 'chord', 'previous') or type(self.value) != int:
            raise ValueError('relative pitch requires degree, chord or previous')
        if self.reference != 'previous' and not 1 <= self.value <= 7:
            raise ValueError('invalid relative index')


@dataclass(frozen=True)
class Note:
    pitch: object = None
    duration: object = 1
    id: str | None = None
    origin: tuple = ()


@dataclass(frozen=True)
class Rest:
    duration: object = 1
    id: str | None = None
    origin: tuple = ()


def seq(*items):
    return tuple(chain.from_iterable((i,) if isinstance(i, (Note, Rest)) else i for i in items))


def sim(*lines, fit='equal'):
    lines = [seq(line) for line in lines]
    totals = [sum(q(e.duration) for e in line) for line in lines]
    if fit not in ('equal', 'pad', 'early') or fit == 'equal' and len(set(totals)) != 1:
        raise ValueError('invalid simultaneous lengths or fit')
    return tuple(line + ((Rest(max(totals) - t),) if t < max(totals) and fit == 'pad' else ())
                 for line, t in zip(lines, totals))


def transform(line, *, transpose=0, reverse=False, axis=None, stretch=1):
    result = []
    for i, e in enumerate(seq(line)):
        changes = dict(duration=q(e.duration) * q(stretch), id=None,
                       origin=(*e.origin, dict(source=e.id or i, transpose=transpose, axis=axis,
                                               reverse=reverse, stretch=pair(stretch))))
        if isinstance(e, Note) and (transpose or axis is not None):
            def shift(p):
                k = c._midi_pitch(p) if isinstance(p, dict) else p
                if type(k) != int:
                    raise ValueError('pitch transform needs resolved input')
                return (k if axis is None else 2 * axis - k) + transpose
            changes['pitch'] = [shift(k) for k in e.pitch] if isinstance(e.pitch, (list, tuple)) else shift(e.pitch)
        result.append(replace(e, **changes))
    return tuple(reversed(result) if reverse else result)


def repeat(line, times):
    return seq(*(transform(line) for _ in range(times)))


def event_data(e):
    if q(e.duration) <= 0:
        raise ValueError('positive duration required')
    item = dict(id=e.id, duration=pair(e.duration), origin=e.origin, rest=isinstance(e, Rest))
    if isinstance(e, Note):
        p = e.pitch
        if isinstance(p, Relative):
            item['relative'] = vars(p)
        elif isinstance(p, (tuple, list)):
            if not all(type(k) == int for k in p):
                raise ValueError('MIDI domain expected')
            item['domain'] = list(dict.fromkeys(p))
        elif p is not None:
            item['pitch'] = c.build_score([[p]])['voices'][0][0]['pitch']
    return item


def extract_pattern(score, *, key, harmony, width, voice=0):
    c.validate_score(score)
    result = []
    for start, _, e in c._time_voice(score['voices'][voice]):
        p, origin = e['pitch'], (dict(source=e['id'], onset=pair(start)),)
        if p is None:
            result.append(Rest(e['duration'], origin=origin))
            continue
        chord = triad(key, harmony[int(start // q(width))])
        pc = c._midi_pitch(p) % 12
        if pc not in chord:
            raise ValueError('pattern requires a chord tone: ' + e['id'])
        result.append(Note(Relative('chord', chord.index(pc) + 1), e['duration'], origin=origin))
    return tuple(result)


@dataclass(frozen=True)
class Grammar:
    length: object
    productions: dict
    start: str = 'bar'
    depth: int = 8
    max_events: int = 64
    version: str = '1'
    direction: int = 1
    colours: tuple = ()
    distance: tuple = (1, 2)
    limit: int = 4096

    @classmethod
    def bar(cls, length, alternatives, **settings):
        return cls(length, {'bar': alternatives}, **settings)

    def expand(self, *, context=None):
        context = context or {}
        if self.direction not in (-1, 1) or min(self.depth, self.max_events, self.limit) <= 0:
            raise ValueError('invalid grammar bounds')
        pending = [([self.start], [], [], Fraction(1), [0])]
        rows, cuts, steps = [], Counter(), 0
        while pending:
            steps += 1
            if steps > self.limit:
                raise ValueError('grammar expansion budget exceeded')
            tokens, events, tree, weight, levels = pending.pop()
            if len(events) > self.max_events or sum(q(d) for _, d in events) > q(self.length):
                cuts['length_or_events'] += 1
                continue
            if not tokens:
                if sum(q(d) for _, d in events) != q(self.length):
                    cuts['length'] += 1
                    continue
                roles = ''.join(r for r, _ in events)
                if roles.rstrip('R').endswith('A'):
                    cuts['approach_without_target'] += 1
                    continue
                rows.append(dict(events=events, tree=tree, weight=pair(weight)))
                continue
            head, *tail = tokens
            level, *rest = levels
            m = re.fullmatch(r'([CSARLX])\((\d+(?:/\d+)?)\)', head)
            if m and q(m[2]) > 0:
                pending.append((tail, events + [[m[1], pair(m[2])]], tree, weight, rest))
                continue
            if head not in self.productions:
                raise ValueError('unknown grammar token: ' + head)
            if level >= self.depth:
                cuts['depth'] += 1
                continue
            for i, option in reversed(list(enumerate(self.productions[head]))):
                w, body, *condition = option
                if q(w) <= 0:
                    raise ValueError('positive production weight required')
                if condition and any(context.get(k) != v for k, v in condition[0].items()):
                    cuts['context'] += 1
                    continue
                parts = body.split()
                pending.append((parts + tail, events, tree + [[head, i, level]], weight * q(w),
                                [level + 1] * len(parts) + rest))
        if not rows:
            raise ValueError('no complete grammar derivation: ' + str(dict(cuts)))
        total = sum(q(r['weight']) for r in rows)
        for row in rows:
            row.update(probability=pair(q(row['weight']) / total), cuts=dict(cuts))
        return rows


def learn_style(score, *, license, version):
    if not license.strip() or not version.strip():
        raise ValueError('training license and version required')
    c.validate_score(score)
    counts = Counter(str(c._midi_pitch(e['pitch']) % 12) for line in score['voices'] for e in line if e['pitch'])
    if not counts:
        raise ValueError('empty training material')
    return dict(license=license, version=version, score_sha256=c.digest(score), counts=dict(counts),
                observations=sum(counts.values()), statistic='pitch_class', smoothing=1)


@dataclass(frozen=True, eq=False)
class HarmonyAt:
    bars: list

    def __eq__(self, symbols):
        if len(symbols) != len(self.bars):
            raise ValueError('one chord per bar required')
        return dict(kind='harmony_at', bars=self.bars, values=symbols)


def harmony_at(bars):
    return HarmonyAt(bars)


def bass_on_root(part='bass'):
    return dict(kind='root', part=part)


def in_scale(part):
    return dict(kind='scale', part=part)


def final_degree(part, degree):
    if degree not in range(1, 8):
        raise ValueError('invalid scale degree')
    return dict(kind='final', part=part, degree=degree)


def chord_tone_on_downbeat(part):
    return dict(kind='downbeat', part=part)


def melodic_motion(part):
    return dict(kind='motion', part=part)


def section_bars(data, section):
    if section is None:
        return range(data['bars'])
    start = 0
    for name, size in data['sections']:
        if name == section:
            return range(start, start + size)
        start += size
    raise ValueError('unknown section: ' + section)


@dataclass(frozen=True, init=False)
class Plan:
    raw: bytes

    def __init__(self, *, key, meter, sections, parts, rules=()):
        scale(key)
        width = 4 * q(meter)
        bars = sum(n for _, n in sections)
        if (not parts or width <= 0 or not sections or len({s for s, _ in sections}) != len(sections)
                or any(type(n) != int or n <= 0 for _, n in sections)
                or any(not 0 <= lo <= hi <= 127 for lo, hi in parts.values())):
            raise ValueError('invalid form or ranges')
        data = dict(version=1, key=key, meter=meter, width=pair(width), sections=sections, bars=bars,
                    names=list(parts), parts=parts, rules=list(rules), chords=['I'], controls=[], preferences=[],
                    lines={}, rhythms={}, shares=[], grammars=[], locks={}, model=None, enabled=False,
                    edit=None, bpm=96, native=None)
        validate_rules(data)
        object.__setattr__(self, 'raw', c.canonical(data))

    @property
    def data(self):
        return json.loads(self.raw)

    @classmethod
    def restore(cls, data):
        if data['version'] != 1:
            raise ValueError('unsupported plan version')
        validate_rules(data)
        obj = object.__new__(cls)
        object.__setattr__(obj, 'raw', c.canonical(data))
        return obj

    @classmethod
    def from_score(cls, score, *, key='C major', names=None, rules=()):
        c.validate_score(score)
        duration = sum(q(e['duration']) for e in score['voices'][0])
        names = names or [f'v{i}' for i in range(len(score['voices']))]
        plan = cls(key=key, meter=pair(duration / 4), sections=[('whole', 1)],
                   parts={p: (0, 127) for p in names}, rules=rules)
        for p, line in zip(names, score['voices'], strict=True):
            plan = plan.bind(p, score=dict(version=1, voices=[line]))
        return plan

    def _update(self, **kwargs):
        return Plan.restore({**self.data, **kwargs})

    def _part(self, part):
        if part not in self.data['names']:
            raise ValueError('unknown part: ' + part)
        return part

    def progression(self, slots, *, keys=None, cadence=None, chorale=False, functional=True):
        from .generator_harmony import progression
        return self._update(**progression(self.data, slots, keys or {}, cadence, chorale, functional))

    def harmony(self, choices, unit='bar'):
        if unit != 'bar' or not choices:
            raise ValueError('nonempty bar harmony required')
        if 'track' in self.data or any(not isinstance(s, str) or not s.isalpha() for s in choices):
            return self.progression([(self.data['width'], choices)] * self.data['bars'])
        for symbol in choices:
            triad(self.data['key'], symbol)
        return self._update(chords=list(dict.fromkeys(choices)))

    def require(self, rule, *, part=None, section=None):
        if isinstance(rule, Grammar):
            return self.propose(part or self.data['names'][0], rule, section=section, hard=True)
        if 'id' in rule:
            if part is not None:
                raise ValueError('specify parts on the rule')
            hard = dict(rule, severity='hard')
            hard.pop('weight', None)
            if section is not None:
                hard['section'] = section
            return self._update(rules=self.data['rules'] + [hard])
        if rule['kind'] == 'harmony_at':
            if not all(b in range(len(self.data['track']) if 'track' in self.data else self.data['bars']) for b in rule['bars']):
                raise ValueError('invalid harmony bar')
        elif rule['kind'] in ('root', 'scale', 'final', 'downbeat'):
            self._part(rule['part'])
        else:
            raise ValueError('unsupported hard rule')
        return self._update(controls=self.data['controls'] + [rule])

    def prefer(self, rule, weight):
        if 'id' in rule:
            return self._update(rules=self.data['rules'] + [weighted(rule, weight)])
        if rule['kind'] != 'motion' or q(weight) < 0:
            raise ValueError('invalid preference or weight')
        self._part(rule['part'])
        return self._update(preferences=self.data['preferences'] + [dict(rule, weight=pair(weight))])

    def rhythm(self, part, bars):
        data = self.data
        if not bars or part in data['lines']:
            raise ValueError('rhythm requires an unbound part and alternatives')
        options = [[event_data(d if isinstance(d, (Rest, Note)) else Note(duration=d)) for d in row] for row in bars]
        if any(sum(q(e['duration']) for e in row) != q(data['width']) for row in options):
            raise ValueError('bar length mismatch')
        return self._update(rhythms={**data['rhythms'], self._part(part): options})

    def _line(self, part, events):
        data = self.data
        length = sum(q(e['duration']) for e in events)
        expected = q(data['width']) * data['bars']
        if length != expected:
            raise ValueError(f'exact fit: expected {expected}, got {length}, difference {length - expected}')
        if part in data['lines'] or part in data['rhythms']:
            raise ValueError('part already has material')
        return self._update(lines={**data['lines'], self._part(part): events})

    def line(self, part, notes):
        return self._line(part, [event_data(e) for e in seq(notes)])

    def bind(self, part, *, score, fit='exact'):
        c.validate_score(score)
        if fit != 'exact' or len(score['voices']) != 1:
            raise ValueError('exact single voice required')
        return self._line(part, [dict(id=e['id'], duration=e['duration'], pitch=e['pitch'], rest=e['pitch'] is None,
                                      fixed=e) for e in score['voices'][0]])

    def lock(self, part, fields):
        data = self.data
        if not set(fields) <= {'onset', 'duration', 'pitch', 'rest'}:
            raise ValueError('invalid lock field')
        return self._update(locks={**data['locks'], self._part(part): sorted(set(data['locks'].get(part, []) + list(fields)))})

    def share(self, part, *, source, target, fields, transpose=0, target_part=None):
        data = self.data
        if len(section_bars(data, source)) != len(section_bars(data, target)):
            raise ValueError('share needs equal section lengths')
        if not fields or not set(fields) <= {'rhythm', 'pitch', 'theme'}:
            raise ValueError('invalid shared fields')
        link = dict(part=self._part(part), target_part=self._part(target_part or part), source=source,
                    target=target, fields=fields, transpose=transpose)
        return self._update(shares=data['shares'] + [link])

    def propose(self, part, grammar, *, section=None, hard=False):
        data = self.data
        if q(grammar.length) != q(data['width']):
            raise ValueError('grammar length mismatch')
        settings = dict(vars(grammar), length=pair(grammar.length))
        entry = dict(part=self._part(part), bars=list(section_bars(data, section)), grammar=settings, hard=hard)
        return self._update(grammars=data['grammars'] + [entry])

    def style(self, model, *, enabled=True):
        if not model.get('license') or not model.get('version') or model.get('statistic') != 'pitch_class':
            raise ValueError('unversioned or unlicensed model')
        return self._update(model=model, enabled=enabled)

    def tempo(self, bpm):
        if type(bpm) != int or bpm <= 0:
            raise ValueError('positive integer bpm required')
        return self._update(bpm=bpm)

    def mode(self, part, *, degrees, ascending, descending, cycle, landing):
        if q(cycle) <= 0 or landing not in degrees or not set(ascending + descending) <= set(degrees):
            raise ValueError('invalid mode or cycle')
        return self._update(native=dict(part=self._part(part), degrees=degrees, ascending=ascending,
                                        descending=descending, cycle=pair(cycle), landing=landing))
