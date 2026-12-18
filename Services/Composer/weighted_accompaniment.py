from bisect import bisect_right
from itertools import accumulate
from random import Random

from .generator_harmony import tones, track
from .generator_plan import Note, Relative, Rest, boundary, pair, q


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
