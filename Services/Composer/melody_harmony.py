from collections.abc import Iterator
from itertools import pairwise

from .composer import _midi_pitch
from .generator import compile_plan
from .generator_harmony import analyze, harmony_parts
from .generator_plan import Plan, q, scale


def _ornament(pitches, i):
    if not 0 < i < len(pitches) - 1:
        return False
    a, b, c = pitches[i-1:i+2]
    return 0 < abs(a-b) <= 2 and 0 < abs(c-b) <= 2 and (a == c or a < b < c or c < b < a)


def _domains(data, name):
    key = data['key']
    if not key.endswith(' major') or not data.get('track'):
        raise ValueError('expected a major-key melody and a harmonic track')
    if name not in harmony_parts(data):
        raise ValueError('expected a pitched melody part')
    line = data['lines'].get(name)
    if not line or any(e['rest'] or not isinstance(e.get('pitch'), dict) for e in line):
        raise ValueError('expected fixed pitches throughout the melody')
    pitches = [_midi_pitch(e['pitch']) for e in line]
    low, high = data['parts'][name]
    if any(not low <= p <= high for p in pitches):
        raise ValueError('melody outside part range')
    pcs = scale(key)
    if any(p % 12 not in pcs for p in pitches):
        raise ValueError('expected a diatonic melody')
    ornaments = [_ornament(pitches, i) for i in range(len(line))]
    offset = index = 0
    for slot in data['track']:
        first = index
        if slot['key'] != key or q(slot['start']) != offset:
            raise ValueError('expected one key and note-aligned chord boundaries')
        while index < len(line) and offset < q(slot['end']):
            offset += q(line[index]['duration'])
            index += 1
        if offset != q(slot['end']) or first == index:
            raise ValueError('expected note-aligned chord boundaries')
        domain = []
        for symbol in slot['choices']:
            if symbol not in ('I', 'ii', 'iii', 'IV', 'V', 'V7', 'vi'):
                raise ValueError('expected major and minor triads or the dominant seventh')
            tones = analyze(key, symbol)['tones']
            flags = [p % 12 in tones for p in pitches[first:index]]
            if not all(flag or ornaments[first+j] for j, flag in enumerate(flags)):
                continue
            if any(not a and not b for a, b in pairwise(flags)):
                continue
            domain.append((symbol, tones[0], frozenset(tones), flags[0], flags[-1]))
        yield domain
    if index != len(line):
        raise ValueError('melody and harmony must end together')


def _connects(left, right):
    symbol, root, tones, _, ends_in_chord = left
    following, next_root, next_tones, starts_in_chord, _ = right
    if not tones.intersection(next_tones) or not (ends_in_chord or starts_in_chord):
        return False
    return symbol != 'V7' or following == symbol or (next_root - root) % 12 == 5


def _paths(domains):
    if not all(domains):
        return
    edges = [{left: [right for right in after if _connects(left, right)] for left in before}
             for before, after in pairwise(domains)]

    reachable = [{last: {last[1]} for last in domains[-1]}]
    for layer in reversed(edges):
        reachable.append({left: {root for right in choices for root in reachable[-1][right]}
                          for left, choices in layer.items()})
    reachable.reverse()

    path: list[tuple[str, int, frozenset[int], bool, bool]] = []
    stack = [iter(domains[0])]
    while stack:
        option = next(stack[-1], None)
        if option is None:
            stack.pop()
            if path:
                path.pop()
            continue
        root = path[0][1] if path else option[1]
        if root not in reachable[len(path)][option]:
            continue
        if len(stack) == len(domains):
            yield tuple(item[0] for item in (*path, option))
            continue
        stack.append(iter(edges[len(path)][option]))
        path.append(option)


def harmonise(plan):
    data = plan.data
    if len(data['names']) != 1:
        raise ValueError('expected a major-key melody and a harmonic track')
    fields = {'version', 'key', 'meter', 'width', 'sections', 'bars', 'names', 'parts', 'chords', 'lines',
              'bpm', 'track', 'meters', 'pickup', 'boundaries'}
    if any(data[k] for k in data.keys() - fields):
        raise ValueError('expected functional=False and no additional constraints')
    yield from _paths(list(_domains(data, data['names'][0])))


def harmonised_plans(plan: Plan, *, melody: str) -> Iterator[Plan]:
    data = plan.data
    domains = list(_domains(data, melody))
    if data['edit'] or any(rule['kind'] == 'harmony_at' for rule in data['controls']):
        allowed = compile_plan(plan).harmony
        domains = [[option for option in domain if option[0] in allowed[f'h:{i}']]
                   for i, domain in enumerate(domains)]
    for symbols in _paths(domains):
        track = [dict(slot, choices=[symbol]) for slot, symbol in zip(data['track'], symbols, strict=True)]
        yield Plan.restore(dict(data, track=track, chords=list(dict.fromkeys(symbols))))
