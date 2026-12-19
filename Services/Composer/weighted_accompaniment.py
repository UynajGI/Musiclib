from bisect import bisect_right
from copy import deepcopy
from fractions import Fraction
from itertools import accumulate
from random import Random

from .generator_harmony import analyze, spelled, tones, track
from .generator_plan import Note, Plan, Relative, Rest, boundary, event_data, pair, q


_STYLE_CYCLES = {
    'swing': {
        'bass': [[(1, [1, 2, 3, 2]), (1, [1, 3, 2, 3])]],
        'chord': [[(1, [(1, 4)]), (1, [(1, 2), (1, 2)]),
                   (1, [(0, 1), (1, 2), (0, 1)]),
                   (1, [(1, Fraction(5, 3)), (1, Fraction(1, 3)), (0, 2)])]],
        'pulse': [[(1, [(51, 1), (51, Fraction(2, 3)), (51, Fraction(1, 3)),
                        (51, 1), (51, Fraction(2, 3)), (51, Fraction(1, 3))])]],
        'accent': [[(1, [0, 44, 0, 44])]],
    },
    'bossa': {
        'bass': [[(1, [(1, Fraction(3, 2)), (3, Fraction(1, 2)),
                       (1, Fraction(3, 2)), (3, Fraction(1, 2))])]],
        'chord': [[(1, [(1, Fraction(3, 2)), (1, Fraction(3, 2)), (1, 1)]),
                   (1, [(1, 4)])],
                  [(1, [(0, 1), (1, Fraction(3, 2)), (1, Fraction(3, 2))]),
                   (1, [(1, 2), (1, 2)])]],
        'pulse': [[(1, [(42, Fraction(1, 2))] * 8)]],
        'accent': [[(1, [(37, Fraction(3, 2)), (37, Fraction(3, 2)), (37, 1)])],
                   [(1, [(0, 1), (37, Fraction(3, 2)), (37, Fraction(3, 2))])]],
    },
}

_STYLE_REFERENCES = {
    'swing': ['https://jazzacademyteacherstoolkit.com/building-a-swing-feel',
              'https://percussion.byu.edu/jazz-style'],
    'bossa': ['https://jazznightschool.org/pages/basic-bossa-nova-groove-for-drummers',
              'https://bnedrumlessons.com.au/wp-content/uploads/2023/04/Bossa-Nova.pdf'],
}


def accompaniment_style(style):
    if style not in _STYLE_CYCLES:
        raise ValueError('expected swing or bossa accompaniment style')
    return dict(style=style, meter=[4, 4], weights='equal across declared variants',
                cycles=deepcopy(_STYLE_CYCLES[style]), references=_STYLE_REFERENCES[style][:])


def _pattern(cells, style, width, size):
    if not isinstance(cells, (list, tuple)) or not cells:
        raise ValueError('nonempty pattern required')
    result = []
    for cell in cells:
        if type(cell) is int:
            cell = (cell, 1)
        if not isinstance(cell, (list, tuple)) or len(cell) != 2:
            raise ValueError('expected (value, duration units)')
        value, units = cell
        if type(units) is bool or q(units) <= 0:
            raise ValueError('positive rational duration units required')
        if type(value) is not int:
            raise ValueError('integer pattern value required')
        if value and style == 'drums' and not 35 <= value <= 81:
            raise ValueError('invalid GM percussion key')
        if value and style != 'drums' and not 1 <= value <= width - size + 1:
            raise ValueError('pattern exceeds chord width')
        result.append([value, pair(units)])
    return result


def weighted_accompaniment(plan, voices, style, alternatives, *, seed, sampling_unit='bar', beats=None):
    data = plan.data
    if sampling_unit not in ('bar', 'harmony'):
        raise ValueError('expected bar or harmony sampling unit')
    if type(seed) is not int:
        raise ValueError('integer seed required')
    if isinstance(voices, str):
        voices = [voices]
    if not isinstance(voices, (tuple, list)) or not voices or any(v not in data['names'] for v in voices):
        raise ValueError('expected named voices')
    if len(set(voices)) != len(voices) or style not in ('chord', 'bass', 'drums'):
        raise ValueError('distinct voices and valid style required')
    if style != 'chord' and len(voices) != 1:
        raise ValueError('one voice required for bass or drums')
    harmony = track(data)
    if sampling_unit == 'bar':
        spans = [(boundary(data, i), boundary(data, i + 1)) for i in range(data['bars'])]
    else:
        spans = [(q(span['start']), q(span['end'])) for span in harmony]
    first, last = spans[0][0], spans[-1][1]
    if beats is not None:
        plan._check_line_window(voices, beats, drums=style == 'drums')
        first, last = map(q, beats)
        if not any(a == first for a, _ in spans) or not any(b == last for _, b in spans):
            raise ValueError('expected complete sampling units')
    width = min(len(tones(data, i, s)) for i, span in enumerate(harmony)
                if q(span['start']) < last and first < q(span['end']) for s in span['choices'])
    weights, patterns = [], []
    for weight, cells in alternatives:
        if type(weight) is not int or weight <= 0:
            raise ValueError('positive integer weight required')
        weights.append(weight)
        patterns.append(_pattern(cells, style, width, len(voices)))
    if not patterns:
        raise ValueError('nonempty alternatives required')
    limits = list(accumulate(weights))
    rng = Random(seed)
    lines: dict[str, list[Note | Rest]] = {v: [] for v in voices}
    choices = []
    for number, (start, end) in enumerate(spans):
        if start < first or end > last:
            continue
        draw = rng.randrange(limits[-1])
        index = bisect_right(limits, draw)
        pattern = patterns[index]
        step = (end - start) / sum(q(units) for _, units in pattern)
        choice = dict(start=pair(start), end=pair(end), index=index, draw=draw, unit=pair(step))
        choice['bar' if sampling_unit == 'bar' else 'slot'] = number
        choices.append(choice)
        for cell, (value, units) in enumerate(pattern):
            duration = step * q(units)
            origin = () if beats is None else (dict(source='weighted_accompaniment', style=style,
                                                     seed=seed, cell=cell, **choice),)
            for i, line in enumerate(lines.values()):
                if not value:
                    line.append(Rest(duration, origin=origin))
                    continue
                pitch = value if style == 'drums' else Relative('chord', value + i)
                line.append(Note(pitch, duration, origin=origin))
    record = dict(style=style, voices=list(voices), seed=seed, sampling_unit=sampling_unit,
                  weights=weights, patterns=patterns, choices=choices)
    if beats is not None:
        record['beats'] = [pair(first), pair(last)]
        for name, line in lines.items():
            plan = plan._replace_line_window(name, line, first, last, 'accompaniment')
        return plan, record
    for name, line in lines.items():
        plan = plan.drum_line(name, line) if style == 'drums' else plan.line(name, line)
    return plan, record


def realize_accompaniment(plan):
    from .generator_check import verify_plan

    data = plan.data
    if not data.get('lead_sheet') or any(len(span['choices']) != 1 for span in data['track']):
        raise ValueError('fixed lead sheet required')
    if data['edit'] or data['locks'] or set(data['lines']) != set(data['names']):
        raise ValueError('complete unedited lines required')
    harmony = [span['choices'][0] for span in data['track']]
    chords = [analyze(span['key'], symbol) for span, symbol in zip(data['track'], harmony, strict=True)]
    ends = [q(span['end']) for span in data['track']]
    bars = [boundary(data, i + 1) for i in range(data['bars'])]
    voices = []
    for name in data['names']:
        low, high = data['parts'][name]
        onset, bar, position = Fraction(0), 0, 0
        voice = []
        for item in data['lines'][name]:
            if onset >= bars[-1] or 'fixed' in item:
                raise ValueError('expected accompaniment material within the score')
            if onset >= bars[bar]:
                bar, position = bisect_right(bars, onset), 0
            pitch = item.get('pitch')
            if not item['rest'] and pitch is None:
                relative = item.get('relative', {})
                if (relative.get('reference') != 'chord' or relative.get('direction', 1) != 1
                        or relative.get('offset', 0) != 0):
                    raise ValueError('expected a fixed pitch or chord position')
                chord = chords[bisect_right(ends, onset)]
                degree = relative['value']
                if not 1 <= degree <= len(chord['tones']):
                    raise ValueError('invalid chord position')
                key = low + (chord['tones'][degree - 1] - low) % 12
                if key > high:
                    raise ValueError(f'no chord pitch in range for {name} at {onset}')
                pitch = spelled(chord, key)
            voice.append(dict(id=item['id'] or f'g:{name}:{bar}:{position}', pitch=pitch, duration=item['duration']))
            onset += q(item['duration'])
            position += 1
        voices.append(voice)
    score = dict(version=1, voices=voices)
    report = verify_plan(plan, score, harmony)
    if report['status'] != 'passed':
        raise ValueError('accompaniment verification failed', report['violations'])
    return score, harmony


def styled_accompaniment(plan, bass, chords, drums, *, style, seed):
    profile = accompaniment_style(style)
    if type(seed) is not int:
        raise ValueError('integer seed required')
    if not isinstance(chords, (tuple, list)) or not chords:
        raise ValueError('nonempty chord voices required')
    if not isinstance(drums, (tuple, list)) or len(drums) != 2:
        raise ValueError('two percussion voices required for pulse and accent')
    names = [bass, *chords, *drums]
    data = plan.data
    if any(name not in data['names'] for name in names) or len(set(names)) != len(names):
        raise ValueError('distinct named bass, chord and percussion voices required')
    if any(name in data['lines'] or name in data['rhythms'] for name in names):
        raise ValueError('part already has material')
    spans = [(boundary(data, i), boundary(data, i + 1)) for i in range(data['bars'])]
    meters = data.get('meters', [data['meter']])
    if any(tuple(meter) != (4, 4) for meter in meters) or any(end - start != 4 for start, end in spans):
        raise ValueError('4/4 bars required for accompaniment style')
    harmony = track(data)
    edges = {point for span in spans for point in span}
    if any(q(span[key]) not in edges for span in harmony for key in ('start', 'end')):
        raise ValueError('bar-aligned harmony required for accompaniment style')
    width = min(len(tones(data, i, chord)) for i, span in enumerate(harmony) for chord in span['choices'])
    roles = {'bass': [bass], 'chord': list(chords), 'pulse': [drums[0]], 'accent': [drums[1]]}
    rng = Random(seed)
    records = {}
    for role, voices in roles.items():
        kind = role if role in ('bass', 'chord') else 'drums'
        cycle = []
        for alternatives in profile['cycles'][role]:
            weights = [weight for weight, _ in alternatives]
            patterns = [_pattern(cells, kind, width, len(voices)) for _, cells in alternatives]
            if any(sum(q(units) for _, units in pattern) != 4 for pattern in patterns):
                raise ValueError('style pattern must cover four beats')
            cycle.append(dict(weights=weights, patterns=patterns))
        lines: dict[str, list[Note | Rest]] = {voice: [] for voice in voices}
        choices = []
        for bar, (start, end) in enumerate(spans):
            phase = bar % len(cycle)
            weights = cycle[phase]['weights']
            draw = rng.randrange(sum(weights))
            index = bisect_right(list(accumulate(weights)), draw)
            pattern = cycle[phase]['patterns'][index]
            choices.append(dict(bar=bar, phase=phase, start=pair(start), end=pair(end), index=index, draw=draw))
            for value, units in pattern:
                for position, line in enumerate(lines.values()):
                    if not value:
                        line.append(Rest(q(units)))
                        continue
                    pitch = value if kind == 'drums' else Relative('chord', value + position)
                    line.append(Note(pitch, q(units)))
        for voice, line in lines.items():
            data['lines'][voice] = [event_data(event) for event in line]
        records[role] = dict(voices=voices, cycle=cycle, choices=choices)
    data['drum_parts'] = [*data.get('drum_parts', ()), *drums]
    return Plan.restore(data), dict(style=style, seed=seed, references=profile['references'], tracks=records,
                      scope='Four-beat bars and bar-aligned harmony. Two percussion voices retain simultaneous layers. '
                            'Fixed pedagogical rhythm variants with equal weights. Symbolic durations and unspecified velocity. '
                            'No chromatic bass approach, chord anticipation across bars or dynamic shaping.')
