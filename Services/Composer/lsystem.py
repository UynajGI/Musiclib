from dataclasses import dataclass
from functools import cache
from itertools import combinations

from .generator_harmony import analyze, track
from .generator_plan import Note, Plan, Rest, pair, q, scale, spell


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


def _check_material(motifs, result, tonic):
    if not isinstance(result, dict) or set(result) != {'notes', 'chords'}:
        raise ValueError('expected a feasible harmonize_motifs result')
    for name, width in (('notes', 3), ('chords', 5)):
        rows = result[name]
        if not isinstance(rows, list) or not rows or any(
                not isinstance(row, list) or len(row) != width or any(type(x) is not int for x in row)
                for row in rows):
            raise ValueError('invalid motif ' + name)
    # Narrowing the search to the pitches used preserves the first solution.
    pitches = [row[0] for row in result['notes']]
    expected = harmonize_motifs(motifs, tonic=tonic, pitch_range=(min(pitches), max(pitches)))
    if result != expected:
        raise ValueError('material does not match motifs or plan key')


def _motif_harmony(plan, chords, step):
    data = plan.data
    key = data['key']
    degrees = scale(key)
    slots = []
    for index, shift, root, _, duration in chords:
        symbol = ('I7', 'ii7', 'iii7', 'IV7', 'V7', 'vi7', 'vii7')[degrees.index(root)]
        pcs = {(shift + offset) % 12 for offset in SEVENTHS[index - 1]}
        if set(analyze(key, symbol)['tones']) != pcs:
            raise ValueError('motif chord has no equivalent diatonic seventh in Plan')
        slots.append((duration * step, symbol))
    fixed = plan.progression(slots, functional=False)
    required = [x for x in data['controls'] if x['kind'] == 'harmony_at']
    if 'track' not in data and data['chords'] != ['I']:
        raise ValueError('motif chords conflict with bar harmony')
    rows = fixed.data['track']
    if 'track' in data or required:
        existing = track(data)
        if len(existing) != len(rows):
            raise ValueError('motif chords conflict with harmonic spans')
        for old, row in zip(existing, rows, strict=True):
            if any(old[k] != row[k] for k in ('start', 'end', 'key')):
                raise ValueError('motif chords conflict with harmonic spans')
            if 'track' in data and row['choices'][0] not in old['choices']:
                raise ValueError('motif chord outside existing choices')
    for rule in required:
        for i, symbol in zip(rule['bars'], rule['values'], strict=True):
            if symbol not in rows[i]['choices']:
                raise ValueError('motif chord conflicts with required harmony')
    if 'track' not in data:
        return fixed
    narrowed = [dict(old, choices=row['choices']) for old, row in zip(data['track'], rows, strict=True)]
    return Plan.restore(dict(data, track=narrowed, chords=fixed.data['chords']))


def apply_motifs(plan: Plan, motifs, result, *, parts, unit) -> Plan:
    motifs = tuple(motifs)
    if not motifs or any(not isinstance(m, Motif) for m in motifs):
        raise ValueError('expected a nonempty motif sequence')
    data = plan.data
    if not data['key'].endswith('major'):
        raise ValueError('motif harmony requires a major key')
    if isinstance(parts, str):
        parts = (parts,)
    voices = 4 if any(m.kind == 'repeat' for m in motifs) else 1
    plan._check_rhythm_parts(parts, voices, None)
    if data['edit'] or any(data['locks'].get(p) for p in parts):
        raise ValueError('cannot replace locked material or an existing revision')
    step = q(unit)
    if isinstance(unit, bool) or step <= 0 or step * sum(m.duration for m in motifs) != plan.boundaries[-1]:
        raise ValueError('expected a positive motif unit and an exact fit to the plan')
    _check_material(motifs, result, scale(data['key'])[0])
    plan = _motif_harmony(plan, result['chords'], step)
    lines: dict[str, list[Note | Rest]] = {part: [] for part in parts}
    pos, slot = 0, -1
    for i, motif in enumerate(motifs):
        if motif.start_chord:
            slot += 1
        source = dict(source='harmonize_motifs', motif=i, **vars(motif), slot=slot,
                      chord=result['chords'][slot], unit=pair(step))
        width = 4 if motif.kind == 'repeat' else 1
        for j in range(motif.length):
            notes = result['notes'][pos:pos + width]
            pos += width
            _, onset, ticks = notes[0]
            for voice, part in enumerate(parts):
                origin = (dict(source, event=j, voice=voice, tick=onset, onset=pair(onset * step)),)
                if voice >= width:
                    lines[part].append(Rest(ticks * step, origin=origin))
                    continue
                pitch = notes[voice][0]
                low, high = data['parts'][part]
                if not low <= pitch <= high:
                    raise ValueError('motif pitch outside part range: ' + part)
                lines[part].append(Note(spell(data['key'], pitch), ticks * step, origin=origin))
    for part, line in lines.items():
        plan = plan.line(part, line)
    return plan
