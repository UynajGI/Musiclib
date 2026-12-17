from dataclasses import dataclass
from functools import cache
from itertools import combinations


def parallel_rewrite(axiom, rules, rounds, *, max_symbols=100000):
    if type(rounds) is not int or rounds < 0 or type(max_symbols) is not int or max_symbols < 1:
        raise ValueError('invalid generation count or symbol limit')
    rows = [tuple(axiom)]
    if len(rows[0]) > max_symbols:
        raise ValueError('axiom exceeds symbol limit')
    for _ in range(rounds):
        children: list[object] = []
        for symbol in rows[-1]:
            for child in rules(symbol):
                if len(children) >= max_symbols:
                    raise ValueError('generation exceeds symbol limit')
                children.append(child)
        rows.append(tuple(children))
    return rows


@dataclass(frozen=True)
class Motif:
    kind: str
    length: int
    start_chord: bool

    def __post_init__(self):
        if self.kind not in ('run', 'repeat', 'down', 'up'):
            raise ValueError('invalid motif kind')
        if type(self.length) is not int or self.length < 1 or type(self.start_chord) is not bool:
            raise ValueError('invalid motif length or chord flag')

    @property
    def duration(self):
        return self.length * {'run': 4, 'repeat': 12, 'down': 8, 'up': 8}[self.kind]


SEVENTHS = ((0, 4, 7, 11), (0, 4, 7, 10), (0, 3, 7, 10), (0, 3, 6, 10),
            (0, 3, 6, 9), (0, 4, 8, 11), (0, 4, 8, 10), (0, 4, 6, 10), (0, 5, 7, 10))


def _chords(tonic):
    scale = {(tonic+d) % 12 for d in (0, 2, 4, 5, 7, 9, 11)}
    for index, intervals in enumerate(SEVENTHS, 1):
        for shift in sorted(scale):
            pcs = frozenset((shift+d) % 12 for d in intervals)
            if pcs <= scale:
                for offset in ((0, 3) if index == 3 else (0,)):
                    yield index, shift, (shift+offset) % 12, pcs


def _realizations(motif, pcs, low, high):
    pitches = tuple(p for p in range(low, high+1) if p % 12 in pcs)
    if motif.kind == 'repeat':
        for a, b, c, d in combinations(pitches, 4):
            if 12 <= d-a <= 24 and b-a > c-b > d-c and len({p % 12 for p in (a,b,c,d)}) == 4:
                yield None, (a, b, c, d)
                return
        return
    # Only the first pitch of an arpeggio constrains any neighbouring motif.
    if motif.kind != 'run':
        ordered = pitches if motif.kind == 'up' else pitches[::-1]
        for i in range(len(ordered)-motif.length+1):
            seq = ordered[i:i+motif.length]
            if abs(seq[0]-seq[-1]) <= 4*motif.length:
                yield seq[0], seq
        return
    for seq in combinations(range(low, high+1), motif.length):
        if seq[-1]-seq[0] > 4*motif.length:
            continue
        if all(p % 12 in pcs or (0 < i < len(seq)-1 and seq[i-1] % 12 in pcs and seq[i+1] % 12 in pcs
                                 and p-seq[i-1] <= 2 and seq[i+1]-p <= 2) for i, p in enumerate(seq)):
            yield None, seq
            return


def harmonize_motifs(motifs, *, tonic=0, pitch_range=(48, 72)):
    motifs = tuple(motifs)
    low, high = pitch_range
    if any(type(x) is not int for x in (tonic, low, high)) or not 0 <= tonic < 12 or not 0 <= low <= high <= 127:
        raise ValueError('invalid tonic or pitch range')
    if not motifs or any(not isinstance(m, Motif) for m in motifs):
        raise ValueError('expected a nonempty motif sequence')
    if not motifs[0].start_chord:
        return None
    chords = tuple(_chords(tonic))
    changes = [i for i, m in enumerate(motifs) if m.start_chord]
    times = [0]
    for motif in motifs:
        times.append(times[-1]+motif.duration)
    ends = dict(zip(changes, changes[1:]+[len(motifs)]))

    @cache
    def realizations(motif, pcs):
        return tuple(_realizations(motif, pcs, low, high))

    @cache
    def search(i, previous, first):
        if i == len(motifs):
            return ()
        motif = motifs[i]
        for chord in chords if motif.start_chord else (previous,):
            index, _, root, pcs = chord
            if motif.start_chord:
                if (i == 0 and root != tonic) or (i == changes[-1] and (root != tonic or index != 1)):
                    continue
                if previous and (not pcs & previous[3] or (len(changes) > 2 and previous[2] == root)):
                    continue
            for new_first, pitches in realizations(motif, pcs):
                if first is not None and new_first is not None and not 1 <= new_first-first <= 3:
                    continue
                suffix = search(i+1, chord, new_first)
                if suffix is not None:
                    return ((chord, pitches),) + suffix
        return None

    solution = search(0, None, None)
    if not solution:
        return None
    harmony: list[list[int]] = []
    notes: list[list[int]] = []
    for i, (chord, pitches) in enumerate(solution):
        motif = motifs[i]
        if motif.start_chord:
            harmony.append([*chord[:3], times[i], times[ends[i]]-times[i]])
        duration = motif.duration // motif.length
        for j in range(motif.length):
            group = pitches if motif.kind == 'repeat' else (pitches[j],)
            notes.extend([p, times[i]+duration*j, duration] for p in group)
    return dict(chords=harmony, notes=notes)
