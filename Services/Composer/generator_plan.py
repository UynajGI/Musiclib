from __future__ import annotations

import json
from bisect import bisect_right
import re
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, chain
from math import lcm

from . import composer as c
from .generator_rules import species_rules, validate_rules, weighted


def q(x):
    if type(x) is Fraction:
        return x
    if isinstance(x, (tuple, list)):
        return c.rational(x)
    if isinstance(x, (int, str, Fraction)):
        return Fraction(x)
    raise ValueError('exact rational required')


def pair(x):
    x = q(x)
    return [x.numerator, x.denominator]


def _meter_series(meter, changes, bars):
    changes = {} if changes is None else changes
    if not isinstance(changes, Mapping) or any(type(i) != int or not 0 < i < bars for i in changes):
        raise ValueError('meter changes require a noninitial bar index')
    meters = []
    for i in range(bars):
        meter = changes.get(i, meter)
        meters.append(meter)
    return meters


def _grid(meters, pickup, bars):
    if len(meters) != bars or any(not isinstance(m, (tuple, list)) or len(m) != 2
                                 or any(type(v) != int or v <= 0 for v in m) for m in meters):
        raise ValueError('one positive time signature per bar required')
    lengths = [4 * q(m) for m in meters]
    if pickup is not None:
        if not 0 < q(pickup) < lengths[0]:
            raise ValueError('pickup must be shorter than the first bar')
        lengths[0] = q(pickup)
    ticks = [Fraction(0)]
    for length in lengths:
        ticks.append(ticks[-1] + length)
    return list(map(pair, ticks))


def boundary(data, bar):
    return q(data['boundaries'][bar]) if 'boundaries' in data else bar * q(data['width'])


def bar_at(data, t):
    if 'boundaries' not in data:
        return int(t // q(data['width']))
    return bisect_right(data['boundaries'], t, key=q) - 1


def bar_size(data, bar):
    return boundary(data, bar + 1) - boundary(data, bar)


def beat_at(data, t):
    bar = bar_at(data, t)
    if bar == 0 and data.get('pickup'):
        return t + q(data['width']) - q(data['pickup'])
    return t - boundary(data, bar)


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
    direction: int = 1
    offset: int = 0

    def __post_init__(self):
        if self.reference not in ('degree', 'chord', 'previous') or type(self.value) != int:
            raise ValueError('relative pitch requires degree, chord or previous')
        if self.reference != 'previous' and not 1 <= self.value <= 7:
            raise ValueError('invalid relative index')
        if (type(self.direction) != int or self.direction not in (-1, 1) or type(self.offset) != int
                or self.reference == 'previous' and self.offset):
            raise ValueError('invalid relative transform')

    def shifted(self, direction, offset):
        # Both endpoints of an interval move, so only its direction changes.
        shift = 0 if self.reference == 'previous' else direction * self.offset + offset
        return replace(self, direction=direction * self.direction, offset=shift)

    def matches(self, midi, choices):
        source = self.direction * (midi - self.offset)
        return 0 <= source <= 127 and self.value <= len(choices) and source % 12 == choices[self.value - 1]

    def data(self):
        if self.direction == 1 and self.offset == 0:
            return dict(reference=self.reference, value=self.value)
        return vars(self).copy()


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
    if type(transpose) != int or axis is not None and type(axis) != int:
        raise ValueError('integer semitone shift and MIDI axis required')
    direction = 1 if axis is None else -1
    offset = transpose if axis is None else 2 * axis + transpose

    def shift(pitch):
        if isinstance(pitch, Relative):
            return pitch.shifted(direction, offset)
        if pitch is None:
            return [direction * k + offset for k in range(128)]
        if isinstance(pitch, (list, tuple)):
            return [shift(k) for k in pitch]
        midi = c._midi_pitch(pitch) if isinstance(pitch, dict) else pitch
        if type(midi) != int:
            raise ValueError('invalid pitch transform input')
        return direction * midi + offset

    result = []
    for i, e in enumerate(seq(line)):
        changes = dict(duration=q(e.duration) * q(stretch), id=None,
                       origin=(*e.origin, dict(source=e.id or i, transpose=transpose, axis=axis,
                                               reverse=reverse, stretch=pair(stretch))))
        if isinstance(e, Note) and (transpose or axis is not None):
            changes['pitch'] = shift(e.pitch)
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
            item['relative'] = p.data()
        elif isinstance(p, (tuple, list)):
            if not all(type(k) == int for k in p):
                raise ValueError('MIDI domain expected')
            item['domain'] = list(dict.fromkeys(k for k in p if 0 <= k <= 127))
        elif type(p) is int:
            item['pitch'] = c._pitch_from_midi(p)
        elif p is not None:
            item['pitch'] = c.build_score([[p]])['voices'][0][0]['pitch']
    return item


def resolve_pattern(line, *, key, harmony, width, low):
    from .generator_harmony import Chord, analyze
    width = q(width)
    if width <= 0 or type(low) is not int or not 0 <= low <= 116 or not harmony:
        raise ValueError('expected positive chord duration, nonempty harmony and a MIDI octave')
    pcs = scale(key)
    symbols = [h.label if isinstance(h,Chord) else h for h in harmony]
    chords = [analyze(key,h)['tones'] for h in symbols]
    result = []
    previous = None
    cursor = Fraction(0)
    for event in seq(line):
        slot = cursor // width
        duration = q(event.duration)
        cursor += duration
        if duration <= 0 or cursor > len(chords)*width:
            raise ValueError('pattern outside harmonic span')
        if isinstance(event, Rest):
            result.append(event)
            continue
        pitch = event.pitch
        if isinstance(pitch, Relative):
            if pitch.reference == 'previous':
                if previous is None:
                    raise ValueError('missing previous pitched event')
                value = previous + pitch.direction * pitch.value
            else:
                choices = pcs if pitch.reference == 'degree' else chords[slot]
                if pitch.value > len(choices):
                    raise ValueError('chord position outside chord')
                base = low + (choices[pitch.value - 1] - low) % 12
                value = pitch.direction * base + pitch.offset
            source = dict(pitch.data(), key=key, chord=symbols[slot], slot=slot)
            event = replace(event, pitch=spell(key,value), origin=(*event.origin,source))
        elif type(pitch) is int or isinstance(pitch,dict):
            value = c._midi_pitch(pitch) if isinstance(pitch,dict) else pitch
        else:
            raise ValueError('pattern requires a determined pitch')
        if not 0 <= value <= 127:
            raise ValueError('resolved pitch outside MIDI range')
        previous = value
        result.append(event)
    return tuple(result)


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


def _grammar_forms(text):
    depth = 0
    tokens = []
    for number, line in enumerate(text.splitlines(), 1):
        for token in re.findall(r'[()]|[^()\s]+', line.partition(';')[0]):
            if token == '(':
                if not depth:
                    first = number
                    tokens = []
                depth += 1
            elif token == ')':
                if not depth:
                    raise ValueError(f'unmatched closing parenthesis at line {number}')
                depth -= 1
            elif not depth:
                continue
            tokens.append(token)
            if not depth and tokens[1] in ('rule', 'base'):
                yield first, ' '.join(tokens).replace('( ', '(').replace(' )', ')')
    if depth:
        raise ValueError(f'unclosed grammar form at line {first}')


@lru_cache(maxsize=256)
def _tickets(weights):
    denominator = lcm(*(w.denominator for w in weights))
    return tuple(accumulate(w.numerator * (denominator // w.denominator) for w in weights))


@lru_cache(maxsize=512)
def _terminal(token):
    match = re.fullmatch(r'([CSARLX])\((\d+(?:/\d+)?)\)', token)
    if match and (duration := q(match[2])) > 0:
        return match[1], duration
    return None


@lru_cache(maxsize=512)
def _java_table(weights, source_weights):
    exact = tuple(q(w) for w in weights)
    if any(w <= 0 for w in exact):
        raise ValueError('positive production weight required')
    total = sum(exact)
    # Grammar.findRule adds doubles in source order, independently of the exact trace probabilities.
    return tuple(accumulate(source_weights)), tuple(pair(w / total) for w in exact)


class _JavaRandom:
    _multiplier = 0x5DEECE66D
    _mask = (1 << 48) - 1

    def __init__(self, seed):
        self.state = (seed ^ self._multiplier) & self._mask

    def _next(self, bits):
        self.state = (self.state * self._multiplier + 11) & self._mask
        return self.state >> (48 - bits)

    def choose(self, offsets):
        draw = ((self._next(26) << 27) + self._next(27)) / (1 << 53) * offsets[-1]
        return min(bisect_right(offsets, draw), len(offsets) - 1)


class _SampleRejected(ValueError):
    def __init__(self, cuts, trace):
        super().__init__('grammar sampling budget exhausted: ' + str(dict(cuts)))
        self.trace = trace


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
    truncate: bool = False
    source_lines: dict | None = None
    java_weights: dict | None = None

    def _settings(self):
        settings = dict(vars(self), length=pair(self.length))
        if self.java_weights is None:
            del settings['java_weights']
        if self.source_lines is None:
            del settings['source_lines']
        return settings

    @classmethod
    def bar(cls, length, alternatives, **settings):
        return cls(length, {'bar': alternatives}, **settings)

    @classmethod
    def from_improvisor(cls, text: str, *, start: str, length, version: str,
                        random_mode: str = 'python', **settings) -> Grammar:
        if random_mode not in ('python', 'java'):
            raise ValueError('expected python or java random mode')
        java_weights: dict[str, list[float]] | None = {} if random_mode == 'java' else None
        if not version.strip():
            raise ValueError('grammar version required')
        rules: dict[str, list[tuple[str, list[str], int]]] = {}
        unsupported: dict[str, int] = {}
        recursive = []
        base = None
        symbol = re.escape(start)
        tail = re.compile(rf'\(rule \({symbol} (\w+)\) \((\w+) '
                          rf'\({symbol} \(- \1 ([1-9]\d*)\)\)\) ([^()\s]+)\)')

        def positive(raw, number):
            try:
                weight = q(raw)
            except (ValueError, ZeroDivisionError) as exc:
                raise ValueError(f'invalid production weight at line {number}') from exc
            if weight <= 0:
                raise ValueError(f'positive production weight required at line {number}')
            return weight

        for number, line in _grammar_forms(text):
            zero = re.fullmatch(rf'\(base \({symbol} 0\) \(\) ([^()\s]+)\)', line)
            if zero:
                if base:
                    raise ValueError(f'duplicate base production at line {number}')
                positive(zero[1], number)
                base = number
                continue
            step = tail.fullmatch(line)
            if step:
                recursive.append((step[2], int(step[3]), step[4], number))
                continue
            match = re.fullmatch(r'\(rule \((\w+)\) \(([^()]*)\) ([^()\s]+)\)', line)
            if not match:
                header = re.match(r'\((?:rule|base) \((\w+)', line)
                if header is None:
                    raise ValueError(f'invalid grammar production at line {number}')
                unsupported.setdefault(header[1], number)
                continue
            rules.setdefault(match[1], []).append((match[3], match[2].split(), number))
        if base or recursive:
            if not base or not recursive or start in rules or start in unsupported:
                number = unsupported.get(start) or base or recursive[0][3]
                raise ValueError(f'unsupported or incomplete recursive production {start} at line {number}')
            slots = q(length)*120
            if slots <= 0 or slots.denominator != 1:
                raise ValueError('expected positive integral Impro-Visor slots')
            remaining = [int(slots)]
            seen: set[int] = set()
            while remaining:
                left = remaining.pop()
                if left in seen:
                    continue
                if len(seen) >= settings.get('limit',cls.limit):
                    raise ValueError('recursive production budget exceeded')
                seen.add(left)
                branches = []
                for segment, decrement, weight, number in recursive:
                    body = [segment]
                    if left > decrement:
                        remaining.append(left-decrement)
                        body.append(f'{start}@{left-decrement}')
                    branches.append((weight, body, number))
                rules[f'{start}@{left}'] = branches
            start = f'{start}@{slots}'
            settings['truncate'] = True
        productions = {}
        sources = {}
        pending: list[tuple[str, int | None]] = [(start, None)]
        while pending:
            name, caller = pending.pop()
            if name in productions:
                continue
            if name in unsupported or name not in rules:
                number = unsupported.get(name, caller)
                location = f' at line {number}' if number else ''
                raise ValueError(f'unsupported or missing production: {name}{location}')
            options = []
            sources[name] = [[number] for _, _, number in rules[name]]
            for raw, body, number in rules[name]:
                weight = positive(raw, number)
                tokens = []
                for token in body:
                    leaf = re.fullmatch(r'([CSARLX])([1-9]\d*)(?:/([1-9]\d*))?(\.*)',token)
                    if not leaf:
                        pending.append((token, number))
                        tokens.append(token)
                        continue
                    duration = Fraction(4,int(leaf[2]))
                    if leaf[3]:
                        count = int(leaf[3])
                        if count<2:
                            raise ValueError(f'invalid tuplet at line {number}')
                        duration *= Fraction(count-1,count)
                    duration *= 2-Fraction(1,2**len(leaf[4]))
                    tokens.append(f'{leaf[1]}({duration})')
                options.append((weight,' '.join(tokens)))
            total = sum(w for w,_ in options)
            productions[name] = [[pair(w/total),body] for w,body in options]
            if java_weights is not None:
                java_weights[name] = [float(w) for w, _ in options]
        return cls(length, productions, start=start, version=version, source_lines=sources,
                   java_weights=java_weights, **settings)

    def sample(self, *, seed: int, context=None, attempts: int = 64) -> tuple[Grammar, dict]:
        from random import Random
        if type(seed) is not int or type(attempts) is not int or attempts < 1:
            raise ValueError('integer seed and positive attempt budget required')
        rng = Random(seed) if self.java_weights is None else _JavaRandom(seed)
        rejected: Counter[str] = Counter()
        last: dict | None = {} if self.java_weights is not None else None
        for attempt in range(attempts):
            rows,cuts = self._derive(context or {}, rng, last)
            rejected.update(cuts)
            if not rows:
                if last is not None:
                    raise _SampleRejected(rejected, last)
                continue
            row, = rows
            body = ' '.join(f'{role}({q(d)})' for role,d in row['events'])
            trace = dict(version=self.version,seed=seed,attempts=attempt+1,cuts=dict(rejected),
                         tree=row['tree'],events=row['events'],branch_probability=row['weight'])
            sources = None
            if 'source_lines' in row:
                trace['source_lines'] = row['source_lines']
                sources = {'bar': [row['source_lines'][:]]}
            if last is not None:
                trace['random_mode'] = 'java'
            return replace(self, start='bar', productions={'bar': [[1, body]]}, source_lines=sources,
                           java_weights=None), trace
        raise ValueError('grammar sampling budget exhausted: '+str(dict(rejected)))

    def expand(self, *, context=None, optional=False):
        rows,cuts = self._derive(context or {}, None, None)
        if not rows:
            if optional and cuts.keys() == {'context'}:
                return []
            raise ValueError('no complete grammar derivation: ' + str(dict(cuts)))
        total = sum(q(r['weight']) for r in rows)
        for row in rows:
            row.update(probability=pair(q(row['weight']) / total), cuts=dict(cuts))
        return rows

    def _derive(self, context, rng, last):
        if self.direction not in (-1, 1) or min(self.depth, self.max_events, self.limit) <= 0:
            raise ValueError('invalid grammar bounds')
        length = q(self.length)
        pending: list[tuple[list[str], list, list, Fraction, list[int], Fraction]] = [
            ([self.start], [], [], Fraction(1), [0], Fraction(0))]
        rows, steps = [], 0
        cuts: Counter[str] = Counter()
        source_weights = self.java_weights if rng is not None else None
        tables: dict[str, tuple] = {}
        numerator = denominator = 1
        while pending:
            steps += 1
            if steps > self.limit:
                raise ValueError('grammar expansion budget exceeded')
            tokens, events, tree, weight, levels, elapsed = pending.pop()
            if elapsed > length:
                if last is not None and self.truncate:
                    events = events[:-1]
                    cuts['length'] += 1
                else:
                    cuts['length_or_events'] += 1
                continue
            if len(events) > self.max_events:
                cuts['length_or_events'] += 1
                continue
            if not tokens or self.truncate and elapsed == length:
                if elapsed != length:
                    cuts['length'] += 1
                    continue
                roles = ''.join(r for r, _ in events)
                if roles.rstrip('R').endswith('A'):
                    cuts['approach_without_target'] += 1
                    continue
                if source_weights is not None:
                    weight = Fraction(numerator, denominator)
                row = dict(events=events, tree=tree, weight=pair(weight))
                if self.source_lines is not None:
                    row['source_lines'] = [n for name, i, _ in tree for n in self.source_lines[name][i]]
                rows.append(row)
                continue
            head, *tail = tokens
            level, *rest = levels
            terminal = _terminal(head)
            if terminal:
                role, duration = terminal
                pending.append((tail, events + [[role, pair(duration)]], tree, weight, rest, elapsed + duration))
                continue
            if head not in self.productions:
                raise ValueError('unknown grammar token: ' + head)
            if level >= self.depth:
                cuts['depth'] += 1
                continue
            if source_weights is not None:
                if head not in tables:
                    choices = self.productions[head]
                    indices, weights = [], []
                    for i, option in enumerate(choices):
                        w = option[0]
                        if len(option) > 2:
                            if q(w) <= 0:
                                raise ValueError('positive production weight required')
                            if any(context.get(k) != v for k, v in option[2].items()):
                                continue
                        indices.append(i)
                        weights.append(tuple(w) if isinstance(w, list) else w)
                    offsets, probabilities = _java_table(tuple(weights), tuple(source_weights[head][i] for i in indices))
                    tables[head] = indices, offsets, probabilities, len(choices) - len(indices)
                indices, offsets, probabilities, skipped = tables[head]
                if skipped:
                    cuts['context'] += skipped
                if not indices:
                    continue
                index = rng.choose(offsets)
                i = indices[index]
                parts = self.productions[head][i][1].split()
                tree.append([head, i, level])
                # Java sampling follows one branch, so the exact probability needs reduction only once.
                top, bottom = probabilities[index]
                numerator *= top
                denominator *= bottom
                pending.append((parts + tail, events, tree, weight, [level + 1] * len(parts) + rest, elapsed))
                continue
            options = []
            for i, option in enumerate(self.productions[head]):
                w, body, *condition = option
                w = q(w)
                if w <= 0:
                    raise ValueError('positive production weight required')
                if condition and any(context.get(k) != v for k, v in condition[0].items()):
                    cuts['context'] += 1
                    continue
                options.append((i,w,body))
            if options and rng is not None:
                bounds = _tickets(tuple(w for _, w, _ in options))
                index = bisect_right(bounds, rng.randrange(bounds[-1]))
                i, _, body = options[index]
                width = bounds[index] - (bounds[index-1] if index else 0)
                options = [(i, Fraction(width, bounds[-1]), body)]
            for i,w,body in reversed(options):
                parts = body.split()
                pending.append((parts + tail, events, tree + [[head, i, level]], weight * w,
                                [level + 1] * len(parts) + rest, elapsed))
        if last is not None and not rows:
            last.update(tree=tree, events=events, random_mode='java')
        return rows,cuts


def learn_style(score, *, license, version, harmony=None, width=4, phrases=None):
    if not license.strip() or not version.strip():
        raise ValueError('training license and version required')
    c.validate_score(score)
    counts = Counter(str(c._midi_pitch(e['pitch']) % 12) for line in score['voices'] for e in line if e['pitch'])
    if not counts:
        raise ValueError('empty training material')
    width = q(width)
    if width<=0:
        raise ValueError('positive training bar width required')
    stats = {k:Counter() for k in ('chord','beat','chord_beat','interval','transition','opening','ending','length')}
    cuts = {q(t) for t in phrases or []}
    for line in score['voices']:
        previous, length = None, 0
        for t,_,e in c._time_voice(line):
            if previous is not None and (t in cuts or not e['pitch']):
                stats['ending'][str(previous%12)] += 1
                stats['length'][str(length)] += 1
                previous, length = None, 0
            if not e['pitch']:
                continue
            k = c._midi_pitch(e['pitch'])
            pc, beat = k%12, t%width
            stats['beat'][f'{beat}:{pc}'] += 1
            if harmony is not None:
                if int(t//width)>=len(harmony):
                    raise ValueError('training harmony shorter than score')
                symbol = harmony[int(t//width)]
                stats['chord'][f'{symbol}:{pc}'] += 1
                stats['chord_beat'][f'{symbol}:{beat}:{pc}'] += 1
            if previous is not None:
                stats['interval'][str(k-previous)] += 1
                stats['transition'][f'{previous%12}:{k-previous}'] += 1
            else:
                stats['opening'][str(pc)] += 1
            previous, length = k, length+1
        if previous is not None:
            stats['ending'][str(previous%12)] += 1
            stats['length'][str(length)] += 1
    return dict(license=license, version=version, score_sha256=c.digest(score), counts=dict(counts),
                observations=sum(counts.values()), statistic='pitch_class', smoothing=1,
                conditional={k:dict(v) for k,v in stats.items()}, width=pair(width),
                harmony=harmony, phrases=[pair(t) for t in sorted(cuts)])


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


def chord_tone_on_downbeat(part, *, grid='score'):
    if grid not in ('score', 'part'):
        raise ValueError('expected score or part downbeat grid')
    return dict(kind='part_downbeat' if grid == 'part' else 'downbeat', part=part)


def part_downbeats(data):
    for rule in data['controls']:
        if rule['kind'] != 'part_downbeat':
            continue
        part = rule['part']
        grid = data['part_meters'][part]
        index = data['names'].index(part)
        for bar in range(int(grid['pickup'] is not None), len(grid['meters'])):
            yield f'part_downbeat_{index}_{bar}', part, bar, q(grid['boundaries'][bar])


def melodic_motion(part):
    return dict(kind='motion', part=part)


def section_bars(data, section):
    if section is None:
        return range(data['bars'])
    for group in data.get('groups', []):
        if section == group['path']:
            a, b = group['start'], group['end']
            return range(sum(n for _,n in data['sections'][:a]), sum(n for _,n in data['sections'][:b]))
    start = 0
    for name, size in data['sections']:
        if name == section:
            return range(start, start + size)
        start += size
    raise ValueError('unknown section: ' + section)


def _merge_source_ties(source):
    merged, chains = [], {}
    active = None
    for event in source:
        tie = event.get('tie')
        if active is None:
            if tie is None or tie is False:
                merged.append(event)
                continue
            if tie != 'start' or event['pitch'] is None:
                raise ValueError('invalid source tie start')
            active = event.copy()
            del active['tie']
            chains[active['id']] = [active['id']]
            continue
        if tie not in ('continue', 'stop') or event['pitch'] != active['pitch']:
            raise ValueError('invalid source tie continuation')
        if any(k in event and active.get(k) != event[k] for k in ('velocity', 'articulation')):
            raise ValueError('conflicting source tie performance')
        active['duration'] = pair(q(active['duration']) + q(event['duration']))
        chains[active['id']].append(event['id'])
        if tie == 'stop':
            merged.append(active)
            active = None
    if active is not None:
        raise ValueError('unterminated source tie')
    return merged, chains


def _bound_material(part, score, fit, target):
    c.validate_score(score)
    if len(score['voices']) != 1 or fit not in ('exact','crop','loop','pad'):
        raise ValueError('single voice and exact, crop, loop or pad fit required')
    source = score['voices'][0]
    if any('id' not in e or 'pitch' not in e for e in source):
        raise ValueError('source events require unique ids and explicit pitches or rests')
    c.score_events(score)
    length = sum(q(e['duration']) for e in source)
    if (fit == 'crop' and length < target or fit in ('pad','loop') and length > target):
        raise ValueError(f'{fit} fit: expected {target}, got {length}')
    if fit == 'exact' and length != target:
        raise ValueError(f'exact fit: expected {target}, got {length}, difference {length-target}')
    chains = {}
    if target != length and fit in ('crop','loop') and any(e.get('tie') for e in source):
        source, chains = _merge_source_ties(source)
    remaining = target
    items, mapping = [], []
    while remaining:
        cycle, index = divmod(len(items),len(source))
        padding = fit == 'pad' and cycle > 0
        e = dict(id=None,pitch=None,duration=pair(remaining)) if padding else source[index]
        duration = min(q(e['duration']),remaining)
        fixed = e if fit == 'exact' else dict(e,id=f'bind:{part}:{len(items)}',duration=pair(duration))
        items.append(dict(id=fixed['id'],duration=fixed['duration'],pitch=fixed['pitch'],
                          rest=fixed['pitch'] is None,fixed=fixed))
        mapping.append(dict(id=fixed['id'],source=e['id'],cycle=None if padding else cycle,
                            duration=pair(duration),trimmed=pair(q(e['duration'])-duration)))
        if e['id'] in chains:
            mapping[-1]['source_ids'] = chains[e['id']][:]
        remaining -= duration
    return items, dict(fit=fit,source=score,source_sha256=c.digest(score),source_length=pair(length),
                       target_length=pair(target),events=mapping)


def rhythm_options(data,part,bar):
    source = data['rhythms'][part]
    return source['by_bar'][bar] if isinstance(source,dict) else source


def _validate_relatives(data):
    def rows():
        yield from data['lines'].values()
        for source in data['rhythms'].values():
            yield from chain.from_iterable(source['by_bar']) if isinstance(source, dict) else source

    for row in rows():
        for item in row:
            if 'relative' not in item:
                continue
            rel = item['relative']
            if (item['rest'] or {'pitch', 'domain', 'fixed'} & item.keys() or not isinstance(rel, dict)
                    or set(rel) not in ({'reference', 'value'}, {'reference', 'value', 'direction', 'offset'})):
                raise ValueError('invalid relative material')
            Relative(**rel)


def _validate_part_meters(data):
    maps = data['part_meters']
    if data['version'] < 2 or not isinstance(maps, dict) or not maps:
        raise ValueError('expected part meters in a plan of version 2 or later')
    occupied = set(data['rhythms']) | set(data.get('bindings', {}))
    occupied.update(g['part'] for g in data['grammars'] if g['hard'])
    occupied.update(t['part'] for t in data.get('textures', []) if t['pattern'] or t['role'] == 'silent')
    for part, grid in maps.items():
        line = data['lines'].get(part)
        if part not in data['names'] or not isinstance(line, list) or not line or part in occupied:
            raise ValueError('part meter requires a dedicated line')
        if (not isinstance(grid, dict) or set(grid) != {'meters', 'pickup', 'boundaries'}
                or not isinstance(grid['meters'], list) or not grid['meters']):
            raise ValueError('invalid part meter map')
        meters, pickup = grid['meters'], grid['pickup']
        if pickup is not None:
            pickup = c.rational(pickup)
        ticks = _grid(meters, pickup, len(meters))
        if c.canonical(ticks) != c.canonical(grid['boundaries']) or q(ticks[-1]) != boundary(data, data['bars']):
            raise ValueError('inconsistent part boundaries or score length')
        if any(not isinstance(e, dict) or 'duration' not in e or type(e.get('rest')) != bool for e in line):
            raise ValueError('invalid part event')
        timed = c._time_voice(line)
        if (any(a >= b for a, b, _ in timed) or timed[-1][1] != q(ticks[-1])
                or not set(map(q, ticks[:-1])) <= {a for a, _, _ in timed}):
            raise ValueError('line must fill each part bar exactly')


def _validate_rhythm_sources(data):
    for part,source in data['rhythms'].items():
        if not isinstance(source,dict):
            continue
        if (set(source)!={'by_bar'} or part not in data['names'] or part in data['lines']
                or len(source['by_bar'])!=data['bars']):
            raise ValueError('expected one rhythm domain per bar')
        for bar,options in enumerate(source['by_bar']):
            if not options or any(sum(q(e['duration']) for e in row)!=bar_size(data,bar) for row in options):
                raise ValueError(f'rhythm length mismatch in bar {bar}')
    for entry in data.get('phrases', []):
        part = entry['part']
        bars = set(section_bars(data, entry['section']))
        if part in data['lines'] or part in data['rhythms'] or any(
                g['part'] == part and bars.intersection(g['bars']) for g in data['grammars']):
            raise ValueError('phrase needs a free rhythm')
        if any(x['part'] == part and (x['pattern'] or x['role'] == 'silent') and
               bars.intersection(section_bars(data, x['section'])) for x in data.get('textures', [])):
            raise ValueError('phrase overlaps texture rhythm')
    for entry in data.get('textures', []):
        if entry['role'] == 'silent' and entry['pattern']:
            raise ValueError('silent texture cannot specify a pattern')
        if not entry['pattern'] and entry['role'] != 'silent':
            continue
        bars = set(section_bars(data, entry['section']))
        if any(g['hard'] and g['part'] == entry['part'] and bars.intersection(g['bars'])
               for g in data['grammars']):
            raise ValueError('hard grammar overlaps texture rhythm')


@dataclass(frozen=True, init=False)
class Plan:
    raw: bytes

    def __init__(self, *, key, meter, sections, parts, rules=(), meter_changes=None, pickup=None):
        scale(key)
        width = 4 * q(meter)
        bars = sum(n for _, n in sections)
        if (not parts or width <= 0 or not sections or len({s for s, _ in sections}) != len(sections)
                or any(type(n) != int or n <= 0 for _, n in sections)
                or any(not 0 <= lo <= hi <= 127 for lo, hi in parts.values())):
            raise ValueError('invalid form or ranges')
        data = dict(version=2, key=key, meter=meter, width=pair(width), sections=sections, bars=bars,
                    names=list(parts), parts=parts, rules=list(rules), chords=['I'], controls=[], preferences=[],
                    lines={}, rhythms={}, shares=[], grammars=[], locks={}, model=None, enabled=False,
                    edit=None, bpm=96, native=None)
        if meter_changes or pickup is not None:
            meters = _meter_series(meter, meter_changes, bars)
            data.update(version=3, meters=meters, pickup=None if pickup is None else pair(pickup),
                        boundaries=_grid(meters, pickup, bars))
        validate_rules(data)
        object.__setattr__(self, 'raw', c.canonical(data))

    @property
    def boundaries(self):
        data = self.data
        return tuple(boundary(data, i) for i in range(data['bars'] + 1))

    @property
    def data(self):
        return json.loads(self.raw)

    @classmethod
    def restore(cls, data):
        if data['version'] not in (1, 2, 3):
            raise ValueError('unsupported plan version')
        if data['version'] == 3:
            bars = sum(size for _, size in data['sections'])
            if (bars != data['bars'] or not bars or data['meter'] != data['meters'][0]
                    or q(data['width']) != 4 * q(data['meter'])
                    or data['boundaries'] != _grid(data['meters'], data['pickup'], bars)):
                raise ValueError('inconsistent bar boundaries')
        elif {'boundaries', 'meters', 'pickup'} & data.keys():
            raise ValueError('meter map requires version 3')
        sections = data['sections']
        if (not sections or any(type(n)!=int or n<=0 for _,n in sections)
                or len({name for name,_ in sections})!=len(sections)
                or type(data['bars'])!=int or sum(n for _,n in sections)!=data['bars']):
            raise ValueError('inconsistent section lengths')
        if 'groups' in data:
            spans = {}
            for i,(name,_) in enumerate(sections):
                path = name.split('/')
                if len(path)!=3 or not all(path):
                    raise ValueError('invalid movement path')
                for parent in (path[0],'/'.join(path[:2])):
                    start,end = spans.get(parent,(i,i))
                    if end!=i:
                        raise ValueError('noncontiguous movement group')
                    spans[parent] = (start,i+1)
            groups = data['groups']
            if (not isinstance(groups,list) or len(groups)!=len(spans)
                    or any(not isinstance(g,dict) or not isinstance(g.get('path'),str)
                           or type(g.get('start'))!=int or type(g.get('end'))!=int for g in groups)
                    or {g['path']:(g['start'],g['end']) for g in groups}!=spans):
                raise ValueError('inconsistent movement groups')
        if 'part_meters' in data:
            _validate_part_meters(data)
        local = [r.get('part') for r in data['controls'] if r['kind'] == 'part_downbeat']
        if len(set(local)) != len(local):
            raise ValueError('duplicate part downbeat rule')
        for part in local:
            grid = data.get('part_meters', {}).get(part)
            if not grid or len(grid['meters']) == 1 and grid['pickup'] is not None:
                raise ValueError('part downbeat requires an independent meter with a full bar')
        if data['version'] >= 2:
            _validate_rhythm_sources(data)
        _validate_relatives(data)
        for part, binding in data.get('bindings',{}).items():
            target = boundary(data,data['bars'])
            if part not in data['names'] or part not in data['lines'] or target <= 0:
                raise ValueError('invalid bound part')
            if binding['fit']=='loop' and target > len(data['lines'][part])*sum(
                    q(e['duration']) for e in binding['source']['voices'][0]):
                raise ValueError('incomplete loop binding')
            items, record = _bound_material(part,binding['source'],binding['fit'],target)
            if record != binding or items != data['lines'][part]:
                raise ValueError('inconsistent material binding')
        if 'lead_sheet' in data:
            if (data['lead_sheet'] is not True or data['version'] < 2 or not data.get('track')
                    or any(data.get(k) for k in ('chorale', 'figured', 'pedal_bass', 'suspensions', 'functional',
                                                  'cadence', 'section_cadences'))):
                raise ValueError('lead sheet requires chord symbols without part-writing constraints')
        if 'drum_parts' in data:
            drums = data['drum_parts']
            if (data['version'] < 2 or not isinstance(drums,list) or not drums
                    or any(not isinstance(p,str) or p not in data['names'] or not data['lines'].get(p) for p in drums)
                    or len(set(drums)) != len(drums) or data.get('chorale') or data.get('figured')
                    or data.get('pedal_bass') in drums or 'orchestra' in data
                    or data.get('track') and not set(data['names']).difference(drums,[data.get('pedal_bass')])):
                raise ValueError('invalid drum parts')
            for part in drums:
                if 'ensemble' in data and data['ensemble'][part]['model']['family'] != 'percussion':
                    raise ValueError('drum line requires percussion')
                for event in data['lines'][part]:
                    if not event['rest'] and ('pitch' not in event or not 35 <= c._midi_pitch(event['pitch']) <= 81):
                        raise ValueError('expected fixed GM drum key 35..81')
        if 'pedal_bass' in data:
            part = data['pedal_bass']
            expected = event_data(Note(Relative('chord',1),boundary(data,data['bars'])))
            if (data['version'] < 2 or not data.get('track') or data.get('chorale') or data.get('figured')
                    or len(data['names']) < 2 or part != data['names'][-1]
                    or c.canonical(data['lines'].get(part)) != c.canonical([expected])):
                raise ValueError('pedal bass requires the last voice below a non-chorale progression')
        if 'first_species' in data:
            cfg = data['first_species']
            if (data['version'] < 2 or not isinstance(cfg,dict) or set(cfg)!={'part','cantus','max_perfect','motion'}
                    or cfg['part']==cfg['cantus'] or any(cfg[k] not in data['names'] for k in ('part','cantus'))
                    or type(cfg['max_perfect'])!=int or cfg['max_perfect']<0
                    or not isinstance(cfg['motion'],list) or len(cfg['motion'])!=2
                    or any(type(n)!=int for n in cfg['motion']) or not 0<=cfg['motion'][0]<=cfg['motion'][1]):
                raise ValueError('invalid first species configuration')
            if any(rule not in data['rules'] for rule in species_rules(cfg['part'],cfg['cantus'])):
                raise ValueError('missing or altered first species rule')
        for link in data.get('motives', []):
            if 'anchors' not in link:
                continue
            anchors = link['anchors']
            if (data['version'] < 2 or not isinstance(anchors, (list, tuple)) or not anchors
                    or any(not isinstance(row, (list, tuple)) or len(row) != 2
                           or any(type(n) != int or n < 0 for n in row) for row in anchors)
                    or len({b for _, b in anchors}) != len(anchors)
                    or type(link['transpose']) != int or type(link['reverse']) != bool
                    or link['axis'] is not None and type(link['axis']) != int):
                raise ValueError('invalid motive anchors')
        if 'suspensions' in data:
            from .generator_harmony import suspension_slots
            suspension_slots(data)
        if 'section_cadences' in data:
            from .generator_harmony import section_cadence_slots
            section_cadence_slots(data)
        if 'media' in data:
            from .generator_structure import validate_media
            validate_media(data)
        if 'performance' in data:
            from .ensemble import validate_performance
            validate_performance(data)
        if 'ensemble' in data:
            from .ensemble import validate_ensemble
            validate_ensemble(data)
        if 'lyrics' in data:
            lyrics = data['lyrics']
            if data['version'] < 2 or not isinstance(lyrics, dict) or not lyrics:
                raise ValueError('invalid lyric assignments')
            end = boundary(data, data['bars'])
            for part, entries in lyrics.items():
                if (part not in data['names'] or part in data.get('drum_parts', [])
                        or not isinstance(entries, list) or not entries):
                    raise ValueError('expected syllables for a pitched part')
                previous = -1
                for entry in entries:
                    if (not isinstance(entry, dict) or set(entry) != {'onset', 'text'}
                            or not isinstance(entry['text'], str) or not entry['text'].strip()
                            or not previous < c.rational(entry['onset']) < end or q(entry['onset']) < 0):
                        raise ValueError('expected ordered syllables at distinct positions within the score')
                    previous = q(entry['onset'])
        if 'workloads' in data:
            players = {entry['player'] for entry in data.get('ensemble', {}).values()}
            limits = data['workloads']
            if (data['version'] < 2 or not isinstance(limits, dict) or not limits or not limits.keys() <= players
                    or any(not isinstance(cfg, dict) or set(cfg) != {'window_ms', 'max_active_ms'}
                           or any(type(ms) != int for ms in cfg.values())
                           or not 0 < cfg['max_active_ms'] <= cfg['window_ms'] for cfg in limits.values())):
                raise ValueError('expected workload limits for assigned players within positive time windows')
        if 'fingerings' in data:
            from .string_fingering import validate_fingerings
            validate_fingerings(data)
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
        data = self.data
        data.pop('lead_sheet', None)
        return Plan.restore({**data, **progression(data, slots, keys or {}, cadence, chorale, functional)})

    def lead_sheet(self, slots, *, keys=None):
        return self.progression(slots, keys=keys, functional=False)._update(lead_sheet=True)

    def harmony(self, choices, unit='bar'):
        if unit != 'bar' or not choices:
            raise ValueError('nonempty bar harmony required')
        if 'track' in self.data or any(not isinstance(s, str) or not s.isalpha() for s in choices):
            data = self.data
            return self.progression([(bar_size(data, i), choices) for i in range(data['bars'])])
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
        elif rule['kind'] in ('root', 'scale', 'final', 'downbeat', 'part_downbeat'):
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

    def prioritize(self, *levels):
        groups = [[level] if isinstance(level,str) else list(level) for level in levels]
        return self._update(priorities=groups)

    def rhythm(self, part, bars):
        data = self.data
        if not bars or part in data['lines']:
            raise ValueError('rhythm requires an unbound part and alternatives')
        options = [[event_data(d if isinstance(d, (Rest, Note)) else Note(duration=d)) for d in row] for row in bars]
        if {sum(q(e['duration']) for e in row) for row in options} != {
                bar_size(data, i) for i in range(data['bars'])}:
            raise ValueError('bar length mismatch')
        return self._update(rhythms={**data['rhythms'], self._part(part): options})

    def rhythm_map(self, part, domains):
        data = self.data
        if data['version'] < 2:
            raise ValueError('rhythm map requires plan version 2 or later')
        options = [[[event_data(e if isinstance(e,(Rest,Note)) else Note(duration=e)) for e in row]
                    for row in choices] for choices in domains]
        return self._update(rhythms={**data['rhythms'],self._part(part):dict(by_bar=options)})

    def part_boundaries(self, part):
        grid = self.data.get('part_meters', {}).get(self._part(part))
        return tuple(map(q, grid['boundaries'])) if grid else self.boundaries

    def polymeter(self, part, *, meter, bars, meter_changes=None, pickup=None, rhythms=None):
        self._part(part)
        data = self.data
        if type(bars) != int or bars <= 0 or isinstance(pickup, bool):
            raise ValueError('expected positive bar count and optional rational pickup')
        if part in data['lines'] or part in data['rhythms']:
            raise ValueError('part already has material')
        meters = _meter_series(meter, meter_changes, bars)
        ticks = _grid(meters, pickup, bars)
        if q(ticks[-1]) != boundary(data, data['bars']):
            raise ValueError('part meter must span the score length')
        if rhythms is None:
            rhythms = [None] * bars
        if not isinstance(rhythms, (list, tuple)) or len(rhythms) != bars:
            raise ValueError('expected one rhythm per part bar')
        line = []
        for bar, row in enumerate(rhythms):
            length = q(ticks[bar + 1]) - q(ticks[bar])
            if row is None:
                row = [length]
            if not isinstance(row, (list, tuple)):
                raise ValueError('expected a sequence of events per part bar')
            events = [event_data(e if isinstance(e, (Note, Rest)) else Note(duration=e)) for e in row]
            if sum(q(e['duration']) for e in events) != length:
                raise ValueError(f'rhythm length mismatch in part bar {bar}')
            line.extend(events)
        grid = dict(meters=meters, pickup=None if pickup is None else pair(pickup), boundaries=ticks)
        return self._update(lines={**data['lines'], part: line}, part_meters={**data.get('part_meters', {}), part: grid})

    def layers(self, section, *, minimum, maximum):
        self.span(section)
        data = self.data
        if type(minimum)!=int or type(maximum)!=int or not 0<=minimum<=maximum<=len(data['names']):
            raise ValueError('expected simultaneous part count within ensemble size')
        entry = dict(section=section,minimum=minimum,maximum=maximum)
        return self._update(layers=data.get('layers',[])+[entry],window_proof=1)

    def _line(self, part, events):
        data = self.data
        length = sum(q(e['duration']) for e in events)
        expected = boundary(data, data['bars'])
        if length != expected:
            raise ValueError(f'exact fit: expected {expected}, got {length}, difference {length - expected}')
        if part in data['lines'] or part in data['rhythms']:
            raise ValueError('part already has material')
        return self._update(lines={**data['lines'], self._part(part): events})

    def line(self, part, notes):
        return self._line(part, [event_data(e) for e in seq(notes)])

    def optimized_rhythm(self, parts, result, *, unit, fit='exact', beats=None):
        if fit not in ('exact', 'pad') or isinstance(unit, bool):
            raise ValueError('expected exact or pad and a positive rational unit')
        step = q(unit)
        if step <= 0:
            raise ValueError('expected a positive rhythm unit')
        improvements = result.get('improvements') if isinstance(result, dict) else None
        if not isinstance(improvements, list) or not improvements or not isinstance(improvements[-1], dict):
            raise ValueError('expected a feasible rhythm result')
        voices = improvements[-1].get('voices')
        if not isinstance(voices, list):
            raise ValueError('expected rhythm voices')
        self._check_rhythm_parts(parts, len(voices), beats)
        return self._rhythm_lines(parts, voices, step, fit, beats)

    def _check_rhythm_parts(self, parts, count, beats):
        data = self.data
        if (not isinstance(parts, (list, tuple)) or not parts or not all(isinstance(p, str) for p in parts)
                or len(set(parts)) != len(parts) or len(parts) != count or not set(parts) <= set(data['names'])):
            raise ValueError('expected one distinct part per rhythm voice')
        self._check_line_window(parts, beats, drums=False)

    def _check_line_window(self, parts, beats, *, drums):
        data = self.data
        occupied = set(data['rhythms']) | {r['part'] for r in data.get('phrases', [])}
        occupied.update(t['part'] for t in data.get('textures', []) if t['pattern'] or t['role'] == 'silent')
        if beats is None:
            occupied.update(data['lines'])
        if occupied.intersection(parts):
            raise ValueError('part already has material')
        if beats is None:
            return
        from .generator_check import edit_fields
        if not data['edit'] or not isinstance(beats, (list, tuple)) or len(beats) != 2:
            raise ValueError('local rhythm replacement requires a reopened selection')
        start, stop = map(q, beats)
        if not 0 <= start < stop <= boundary(data, data['bars']):
            raise ValueError('invalid rhythm window')
        for part in parts:
            if not {'pitch', 'duration', 'onset', 'rest'} <= edit_fields(data, part, start, stop):
                raise ValueError('rhythm window is locked')
            if (part not in data['lines'] or part in data.get('bindings', {})
                    or (part in data.get('drum_parts', [])) != drums):
                kind = 'drum' if drums else 'pitched'
                raise ValueError(f'expected a {kind} line without a material binding')
            for a, b, item in c._time_voice(data['lines'][part]):
                if a < start < b or a < stop < b:
                    raise ValueError('rhythm window cuts through an event')
                if start <= a < stop and 'fixed' in item:
                    raise ValueError('rhythm window overlaps a material binding')

    def _rhythm_lines(self, parts, voices, step, fit, beats):
        start, stop = (q(0), self.boundaries[-1]) if beats is None else tuple(map(q, beats))
        end = stop-start
        plan = self
        for index, (part, row) in enumerate(zip(parts, voices)):
            if not isinstance(row, list) or not row or any(type(d) != int or d <= 0 for d in row):
                raise ValueError('expected positive integer rhythm durations')
            source = dict(source='optimize_rhythm', voice=index, unit=pair(step))
            events: list[Note | Rest] = [Note(duration=d * step, origin=(dict(source, event=i, units=d),))
                                         for i, d in enumerate(row)]
            remaining = end - sum(row) * step
            if fit == 'pad' and remaining > 0:
                events.append(Rest(remaining, origin=(dict(source, fit='pad', added=pair(remaining)),)))
            if beats is None:
                plan = plan.line(part, events)
                continue
            if remaining < 0 or remaining > 0 and fit == 'exact':
                raise ValueError('rhythm length must match the edit window')
            plan = plan._replace_line_window(part, events, start, stop, 'rhythm')
        return plan

    def _replace_line_window(self, part, events, start, stop, operation):
        data = self.data
        old = data['edit']['score']['voices'][data['names'].index(part)]
        identities = {(a, b): event['id'] for a, b, event in c._time_voice(old)}
        prefix, suffix = [], []
        for a, b, item in c._time_voice(data['lines'][part]):
            if b <= start or a >= stop:
                kept = item if item['id'] else dict(item, id=identities[a, b])
                (prefix if b <= start else suffix).append(kept)
        revision = c.digest([data['edit']['parent'], part, pair(start), pair(stop)])
        middle = [dict(event_data(e), id=f'{operation}:{revision}:{i}') for i, e in enumerate(events)]
        data['lines'][part] = prefix + middle + suffix
        return Plan.restore(data)

    def lyrics(self, part, syllables):
        entries = [dict(onset=pair(t), text=text) for t, text in syllables]
        return self._update(lyrics={**self.data.get('lyrics', {}), self._part(part): entries})

    def drum_line(self, part, notes):
        plan = self.line(part,notes)
        return plan._update(drum_parts=[*self.data.get('drum_parts',()),part])

    def bind(self, part, *, score, fit='exact'):
        data = self.data
        items, record = _bound_material(self._part(part),score,fit,boundary(data,data['bars']))
        plan = self._line(part,items)
        if fit == 'exact':
            return plan
        return plan._update(bindings={**data.get('bindings',{}),part:record})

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
        if any(q(grammar.length) != bar_size(data, i) for i in section_bars(data, section)):
            raise ValueError('grammar length mismatch')
        settings = grammar._settings()
        entry = dict(part=self._part(part), bars=list(section_bars(data, section)), grammar=settings, hard=hard)
        return self._update(grammars=data['grammars'] + [entry])

    def style(self, model, *, enabled=True):
        if not model.get('license') or not model.get('version') or model.get('statistic') != 'pitch_class':
            raise ValueError('unversioned or unlicensed model')
        return self._update(model=model, enabled=enabled)

    def perform(self, *, seed, jitter_ms=0, cues=(), tempi=(), velocity=None, sustain=None):
        settings = dict(seed=seed,jitter_ms=jitter_ms,cues=[pair(t) for t in cues],
                        tempi=[[pair(t),v] for t,v in tempi],velocity=dict(velocity or {}))
        if sustain:
            settings['sustain'] = {player: [[pair(a), pair(b)] for a, b in spans]
                                   for player, spans in sustain.items()}
        return self._update(performance=settings)

    def media(self, *, fps, cues=(), edges=(), path=(), check_players=False):
        marks = [dict(part=part,beat=pair(beat),frame=frame,tolerance=pair(tolerance))
                 for part,beat,frame,tolerance in cues]
        media = dict(fps=pair(fps),cues=marks,edges=[[a,b] for a,b in edges],path=list(path))
        if check_players is not False:
            media['check_players'] = check_players
        return self._update(media=media,window_proof=1)

    def tempo(self, bpm):
        if type(bpm) != int or bpm <= 0:
            raise ValueError('positive integer bpm required')
        return self._update(bpm=bpm)

    @classmethod
    def movements(cls, *, key, meter, movements, parts, rules=(), meter_changes=None, pickup=None):
        sections, groups = [], []
        for movement, paragraphs in movements.items():
            first = len(sections)
            for paragraph, phrases in paragraphs.items():
                start = len(sections)
                for phrase, length in phrases.items():
                    path = (movement, paragraph, phrase)
                    if any(not isinstance(name,str) or not name or '/' in name for name in path):
                        raise ValueError('invalid movement path')
                    sections.append(('/'.join(path), length))
                if start == len(sections):
                    raise ValueError('empty paragraph')
                groups.append(dict(path=movement+'/'+paragraph, start=start, end=len(sections)))
            if first == len(sections):
                raise ValueError('empty movement')
            groups.append(dict(path=movement, start=first, end=len(sections)))
        plan = cls(key=key, meter=meter, sections=sections, parts=parts,
                   meter_changes=meter_changes, pickup=pickup)
        return plan._update(groups=groups, rules=list(rules))

    def span(self, section):
        from .generator_structure import section_span
        return section_span(self.data, section)

    def density(self, part, section, *, minimum, maximum):
        if type(minimum) != int or type(maximum) != int or not 0 <= minimum <= maximum:
            raise ValueError('expected nonnegative attack counts')
        self.span(section)
        data = self.data
        entry = dict(part=self._part(part), section=section, minimum=minimum, maximum=maximum)
        return self._update(densities=data.get('densities', []) + [entry])

    @classmethod
    def form(cls, *, key, meter, lengths, order, parts, returns, rules=()):
        seen = Counter()
        sections, links = [], []
        for name in order:
            seen[name] += 1
            label = name if seen[name] == 1 else f'{name}.{seen[name]}'
            sections.append((label,lengths[name]))
            if name != label:
                links.append((name,label))
        plan = cls(key=key,meter=meter,sections=sections,parts=parts,rules=rules)
        for name,label in links:
            for p in returns:
                plan = plan.share(p,source=name,target=label,fields=['theme'])
        return plan

    def phrase(self, part, section, grammar):
        d = self.data
        bars = section_bars(d, section)
        if q(grammar.length) != boundary(d, bars.stop) - boundary(d, bars.start):
            raise ValueError('phrase length mismatch')
        if part in d['lines'] or part in d['rhythms'] or any(x['part']==part and set(section_bars(d,section)) & set(x['bars']) for x in d['grammars']):
            raise ValueError('phrase needs a free rhythm')
        entries = [x for x in d.get('phrases',[]) if (x['part'],x['section']) != (part,section)]
        cfg = grammar._settings()
        return self._update(phrases=entries+[dict(part=self._part(part),section=section,grammar=cfg)])

    def contour(self, part, section, *, peak=None, ending=None):
        d = self.data
        bars = section_bars(d,section)
        if peak is not None and bar_at(d, q(peak)) not in bars or ending is not None and ending not in range(1,8):
            raise ValueError('invalid climax or ending')
        item = dict(part=self._part(part),section=section,peak=pair(peak) if peak is not None else None,ending=ending)
        return self._update(contours=d.get('contours',[])+[item])

    def develop(self, part, beats, *, at, target=None, transpose=0, axis=None, reverse=False, stretch=1,
                anchors=None, replace=False):
        d = self.data
        a,b = map(q,beats)
        end = boundary(d, d['bars'])
        if not 0 <= a < b <= end or not 0 <= q(at) < q(at)+(b-a)*q(stretch) <= end:
            raise ValueError('invalid motive window')
        item = dict(part=self._part(part),target=self._part(target or part),start=pair(a),end=pair(b),at=pair(at),
                    transpose=transpose,axis=axis,reverse=reverse,stretch=pair(stretch))
        if anchors is not None:
            item['anchors'] = anchors
        motives = d.get('motives', [])
        if not replace:
            return self._update(motives=motives + [item])
        from .generator_check import edit_fields
        fields = ('part', 'target', 'start', 'end', 'at', 'stretch')
        matches = [i for i, link in enumerate(motives) if all(link[k] == item[k] for k in fields)]
        if len(matches) != 1:
            raise ValueError('expected a unique motive with matching source and target windows')
        stop = q(at) + (b - a) * q(stretch)
        if not d['edit'] or 'pitch' not in edit_fields(d, item['target'], q(at), stop):
            raise ValueError('motive target is locked')
        motives[matches[0]] = item
        return self._update(motives=motives)

    def canon(self, part, target, *, delay, transpose=0):
        d = self.data
        delay = q(delay)
        if delay <= 0:
            raise ValueError('positive delay required')
        stop = boundary(d, d['bars']) - delay
        plan = self.develop(part, (0, stop), at=delay, target=target, transpose=transpose)
        if target in d['lines'] or target in d['rhythms'] or any(
                x['part'] == target for field in ('phrases','grammars','textures') for x in d.get(field, [])):
            return plan
        source = d['lines'].get(part)
        options = d['rhythms'].get(part, [])
        if isinstance(options,dict):
            if all(len(rows)==1 for rows in options['by_bar']):
                source = [e for rows in options['by_bar'] for e in rows[0]]
        elif not source and len(options) == 1:
            source = options[0] * d['bars']
        if not source:
            return plan
        answer = [Rest(delay)]
        elapsed = Fraction(0)
        for event in source:
            duration = q(event['duration'])
            elapsed += duration
            if elapsed > stop:
                raise ValueError('canon window must end on a source event boundary')
            answer.append(Rest(duration) if event['rest'] else Note(duration=duration))
            if elapsed == stop:
                break
        return plan.line(target, answer)

    def sequence(self, part, beats, *, step, copies):
        a,b = map(q,beats)
        plan = self
        for i in range(1,copies+1):
            plan = plan.develop(part,beats,at=a+i*(b-a),transpose=i*step)
        return plan

    def period(self, part, question, answer, *, motive, transpose=0):
        from .generator_structure import section_span
        a,b = section_span(self.data,question)
        t,u = section_span(self.data,answer)
        if q(motive)>=min(b-a,u-t):
            raise ValueError('leave room for contrasting endings')
        plan = self.develop(part,(a,a+q(motive)),at=t,transpose=transpose)
        return plan.contour(part,question,ending=5).contour(part,answer,ending=1)

    def first_species(self, part, *, cantus, max_perfect, motion):
        data = self.data
        if 'first_species' in data:
            raise ValueError('first species pair already defined')
        rules = data['rules'] + species_rules(part,cantus)
        return self._update(rules=rules,first_species=dict(part=part,cantus=cantus,
                            max_perfect=max_perfect,motion=list(motion)))

    def polyphony(self):
        d = self.data
        if len(d['names']) < 2 or any(den < 1 or den & (den - 1) for _, den in d.get('meters', [d['meter']])):
            raise ValueError('polyphony requires two parts and a binary meter denominator')
        return self._update(polyphony=True)

    def ensemble(self, assignments, *, registry=None):
        from .ensemble import ensemble
        return self._update(ensemble=ensemble(self.data, assignments, registry or {}),window_proof=1)

    def workload(self, *, player, window_ms, max_active_ms):
        limits = self.data.get('workloads', {})
        limits[player] = dict(window_ms=window_ms, max_active_ms=max_active_ms)
        return self._update(workloads=limits)

    def fingering(self, *, player, tuning, positions, finger_offsets, shift_ms, max_stopped, max_nodes=50000):
        settings = dict(tuning=tuning, positions=positions, finger_offsets=finger_offsets,
                        shift_ms=shift_ms, max_stopped=max_stopped, max_nodes=max_nodes)
        players = self.data.get('fingerings', {})
        players[player] = settings
        return self._update(fingerings=players)

    def double(self, part, target, *, octaves=0):
        data = self.data
        if self._part(part)==self._part(target) or type(octaves)!=int:
            raise ValueError('doubling requires distinct parts and integer octaves')
        plan = self
        if (target not in data['lines'] and target not in data['rhythms'] and not any(
                x['part']==target for field in ('phrases','grammars','textures') for x in data.get(field,[]))):
            def outline(items):
                return [Rest(q(e['duration'])) if e['rest'] else Note(duration=q(e['duration'])) for e in items]
            if part in data['lines']:
                plan = plan.line(target,outline(data['lines'][part]))
            elif part in data['rhythms']:
                domains = [[outline(row) for row in rhythm_options(data,part,i)
                            if sum(q(e['duration']) for e in row)==bar_size(data,i)] for i in range(data['bars'])]
                plan = plan.rhythm_map(target,domains)
        return plan.share(part,source=None,target=None,target_part=target,fields=['theme'],transpose=12*octaves)

    def accompany(self, voices, style, *, pattern=None):
        from .ensemble import accompany
        return accompany(self, voices, style, pattern)

    def orchestrate(self, desks):
        from .generator_structure import DESKS
        if set(desks)!=set(self.data['names']):
            raise ValueError('one desk per part required')
        result = {}
        for p,item in desks.items():
            desk,technique = (item,'ordinary') if isinstance(item,str) else item
            techniques = ('flutter',) if desk=='flute' else ('pizzicato','mute','harmonic','sulPonticello')
            if desk not in DESKS or technique not in ('ordinary',*techniques):
                raise ValueError('invalid desk or technique')
            result[p] = dict(desk=desk,technique=technique)
        return self._update(orchestra=result)

    def texture(self, part, section, role, *, pattern=()):
        d = self.data
        section_bars(d,section)
        if role not in ('melody','bass','accompaniment','silent') or any(n not in range(8) for n in pattern):
            raise ValueError('invalid role or pattern')
        entry = dict(part=self._part(part),section=section,role=role,pattern=list(pattern))
        existing = [x for x in d.get('textures',[]) if (x['part'],x['section'])!=(part,section)]
        return self._update(textures=existing+[entry])

    def mode(self, part, *, degrees, ascending, descending, cycle, landing):
        if q(cycle) <= 0 or landing not in degrees or not set(ascending + descending) <= set(degrees):
            raise ValueError('invalid mode or cycle')
        return self._update(native=dict(part=self._part(part), degrees=degrees, ascending=ascending,
                                        descending=descending, cycle=pair(cycle), landing=landing))
