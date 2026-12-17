from itertools import pairwise

from .composer import _midi_pitch
from .generator_harmony import analyze
from .generator_plan import q, scale


def _ornament(pitches, i):
    if not 0 < i < len(pitches) - 1:
        return False
    a, b, c = pitches[i-1:i+2]
    return 0 < abs(a-b) <= 2 and 0 < abs(c-b) <= 2 and (a == c or a < b < c or c < b < a)


def _domains(data):
    key = data['key']
    if not key.endswith(' major') or len(data['names']) != 1 or 'track' not in data:
        raise ValueError('expected a major-key melody and a harmonic track')
    fields = {'version', 'key', 'meter', 'width', 'sections', 'bars', 'names', 'parts', 'chords', 'lines',
              'bpm', 'track', 'meters', 'pickup', 'boundaries'}
    if any(data[k] for k in data.keys() - fields):
        raise ValueError('expected functional=False and no additional constraints')
    name = data['names'][0]
    line = data['lines'].get(name)
    if not line or any(not isinstance(e.get('pitch'), dict) for e in line):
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


def harmonise(plan):
    domains = list(_domains(plan.data))
    edges = [{left: [right for right in after if _connects(left, right)] for left in before}
             for before, after in pairwise(domains)]

    def extend(path):
        if len(path) == len(domains):
            if path[0][1] == path[-1][1]:
                yield tuple(item[0] for item in path)
            return
        for option in edges[len(path)-1][path[-1]]:
            yield from extend((*path, option))

    for first in domains[0]:
        yield from extend((first,))
