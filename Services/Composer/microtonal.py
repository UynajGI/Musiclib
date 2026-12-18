from array import array
from hashlib import sha256
from itertools import permutations, product
import math
from pathlib import Path

from . import composer as c, native_audio
from .generator_plan import pair


_ROOTS = (0, 1, 7, 11, 12, 18, 19, 23, 30, 31, 41, 42, 49, 53, 54, 60, 61, 65, 71)
_PROGRESSIONS = (0, 19, 23, 30, 42, 49, 53)
_CHORDS = ((0, 23, 42, 58), (42, 19, 0, 56))
_DOMAINS = ((354, 426), (342, 414), (330, 402), (288, 360))


def _hz(degree):
    return 440 * 2 ** ((degree - 414) / 72)


def _voicings(root, shape):
    for pcs in permutations((pc + root) % 72 for pc in shape):
        domains = [range(lo + (pc - lo) % 72, hi + 1, 72) for pc, (lo, hi) in zip(pcs, _DOMAINS, strict=True)]
        for notes in product(*domains):
            if all(a > b for a, b in zip(notes, notes[1:])):
                yield notes


def _fixed_degrees(fixed, count):
    if fixed is None:
        return [[None] * 4 for _ in range(count)]
    if (not isinstance(fixed, (list, tuple)) or len(fixed) != count
            or any(not isinstance(row, (list, tuple)) or len(row) != 4
                   or any(p is not None and type(p) is not int for p in row) for row in fixed)):
        raise ValueError('expected four fixed Partch degrees or nulls per chord')
    return fixed


def _motion(previous, pitches, root):
    motion = tuple(abs(a - b) for a, b in zip(previous, pitches, strict=True))
    if max(motion) > 42 or (motion[-1] > 12 and pitches[-1] % 72 != root):
        return None
    return motion


def _partch_domains(fixed):
    choices = {(root, index): sorted(_voicings(root, shape), key=lambda p: p[-1] % 72 != root)
               for root in _ROOTS for index, shape in enumerate(_CHORDS, 1)}
    domains = []
    for i, row in enumerate(fixed):
        endpoint = i in (0, len(fixed) - 1)
        pins = [(v, p) for v, p in enumerate(row) if p is not None]
        options = {}
        for key, notes in choices.items():
            if endpoint and key[0] != 0:
                continue
            matches = [ps for ps in notes if (not endpoint or ps[-1] % 72 == 0)
                       and all(ps[v] == p for v, p in pins)]
            if matches:
                options[key] = matches
        if not options:
            return []
        domains.append(options)

    endpoints = domains[0].keys() & domains[-1].keys()
    if not endpoints:
        return []
    for i in (0, -1):
        domains[i] = {key: domains[i][key] for key in endpoints}
    forced = [next(iter(d)) for d in domains[:-1] if len(d) == 1]
    if len(set(forced)) != len(forced):
        return []
    for options in domains:
        if len(options) > 1:
            for key in forced:
                options.pop(key, None)

    # Propagate an unreachable fixed suffix before exploring any free prefix.
    for i in reversed(range(len(domains) - 1)):
        options = domains[i]
        for key, notes in list(options.items()):
            following = [(root, ps) for (root, _), group in domains[i + 1].items()
                         if (root - key[0]) % 72 in _PROGRESSIONS for ps in group]
            reachable = [ps for ps in notes if any(_motion(ps, nxt, root) for root, nxt in following)]
            if reachable:
                options[key] = reachable
            else:
                del options[key]
        if not options:
            return []
    return domains


def partch_progression(*, count: int = 10, min_root_positions: int = 6, min_steps: int = 2,
                       fixed: list[list[int | None]] | None = None,
                       exclude: list[list[int]] | None = None) -> list[dict]:
    if (any(type(n) is not int for n in (count, min_root_positions, min_steps))
            or not 2 <= count <= 2 * len(_ROOTS) + 1 or not 0 <= min_root_positions <= count
            or not 0 <= min_steps < count):
        raise ValueError('invalid progression size or constraints')
    fixed = _fixed_degrees(fixed, count)
    if exclude is not None and any(None in row for row in _fixed_degrees(exclude, count)):
        raise ValueError('expected a complete Partch progression to exclude')
    domains = _partch_domains(fixed)
    if not domains:
        return []
    path: list[tuple[int, int, tuple[int, ...]]] = []
    used = set()

    def search(positions, steps, changed):
        left = count - len(path)
        if positions + left < min_root_positions or min(steps) + left < min_steps:
            return False
        if left == 0:
            return changed
        choices = domains[len(path)]
        first = not path
        last = left == 1
        roots = (0,) if first or last else ((path[-1][0] + d) % 72 for d in _PROGRESSIONS)
        for root in roots:
            if last and -path[-1][0] % 72 not in _PROGRESSIONS:
                continue
            for index in ((path[0][1],) if last else (1, 2)):
                key = root, index
                if not last and key in used:
                    continue
                for pitches in choices.get(key, ()):
                    grounded = pitches[-1] % 72 == root
                    updated = steps
                    if not first:
                        motion = _motion(path[-1][2], pitches, root)
                        if motion is None:
                            continue
                        updated = tuple(n + (d <= 12) for n, d in zip(steps, motion[:3], strict=True))
                    different = changed or exclude is None or pitches != tuple(exclude[len(path)])
                    path.append((root, index, pitches))
                    used.add(key)
                    if search(positions + grounded, updated, different):
                        return True
                    path.pop()
                    if not last:
                        used.remove(key)
        return False

    if not search(0, (0, 0, 0), False):
        return []
    return [dict(root=root, index=index, pitches=list(notes), hz=[_hz(p) for p in notes])
            for root, index, notes in path]


def _check_progression(rows):
    if not isinstance(rows, list) or not 2 <= len(rows) <= 2 * len(_ROOTS) + 1:
        raise ValueError('expected a nonempty Partch progression of 2 to 39 chords')
    seen = set()
    steps = [0, 0, 0]
    positions = 0
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or set(row) != {'root', 'index', 'pitches', 'hz'}:
            raise ValueError('invalid Partch chord fields')
        root, index, notes, hz = row['root'], row['index'], row['pitches'], row['hz']
        if type(root) is not int or root not in _ROOTS or type(index) is not int or index not in (1, 2):
            raise ValueError('invalid Partch root or chord index')
        if (not isinstance(notes, list) or len(notes) != 4 or any(type(p) is not int for p in notes)
                or tuple(notes) not in _voicings(root, _CHORDS[index - 1])):
            raise ValueError('invalid Partch voicing')
        if (not isinstance(hz, list) or len(hz) != 4
                or any(type(f) not in (int, float) or not math.isclose(f, _hz(p), rel_tol=1e-12)
                       for p, f in zip(notes, hz, strict=True))):
            raise ValueError('frequency disagrees with 72-EDO degree')
        grounded = notes[-1] % 72 == root
        positions += grounded
        if i in (0, len(rows) - 1) and (root != 0 or not grounded or index != rows[0]['index']):
            raise ValueError('invalid Partch endpoints')
        if i == 0:
            continue
        if (root, index) in seen or (root - rows[i - 1]['root']) % 72 not in _PROGRESSIONS:
            raise ValueError('invalid Partch chord progression')
        seen.add((root, index))
        motion = [abs(a - b) for a, b in zip(rows[i - 1]['pitches'], notes, strict=True)]
        if max(motion) > 42 or (motion[-1] > 12 and not grounded):
            raise ValueError('invalid Partch voice motion')
        for voice in range(3):
            steps[voice] += motion[voice] <= 12
    return dict(root_positions=positions, upper_steps=steps)


def _partch_data(rows, durations, bpm):
    counts = _check_progression(rows)
    if type(bpm) is not int or not 4 <= bpm <= 1000:
        raise ValueError('invalid Partch tempo')
    if (not isinstance(durations, (list, tuple)) or len(durations) != len(rows)
            or any(isinstance(d, bool) for d in durations)):
        raise ValueError('expected one exact duration per chord')
    lengths = [pair(d) for d in durations]
    voices: list[list[dict]] = [[], [], [], []]
    for i, (row, duration) in enumerate(zip(rows, lengths, strict=True)):
        for voice, degree, hz in zip(voices, row['pitches'], row['hz'], strict=True):
            midi = (degree + 3) // 6
            source = dict(kind='partch_progression', chord=i, root=row['root'], index=row['index'],
                          degree=degree, hz=hz, exchange_error_cents=(6 * midi - degree) * 100 / 6)
            voice.append(dict(pitch=midi, duration=duration, source=source))
    native = dict(edo=72, reference_degree=414, reference_hz=440, projection='12-EDO-nearest-ties-up',
                  rows=rows, durations=lengths, **counts)
    spec = c.empty_spec(rules=[dict(id='tempo', value=bpm)], partch=native)
    return c.build_score([list(line) for line in voices]), spec


def partch_project(rows: list[dict], *, durations=None, bpm: int = 96, title: str = 'Partch 72-EDO') -> dict:
    if durations is None and isinstance(rows, list):
        durations = [1] * len(rows)
    score, spec = _partch_data(rows, durations, bpm)
    return c.new_project(title, score, spec)


def verify_partch(version: dict) -> dict:
    try:
        native = version['spec']['partch']
        score, spec = _partch_data(native['rows'], native['durations'], c.tempo(version))
        for key, expected in (('score', score), ('spec', spec)):
            if c.digest(version[key]) != version[key + '_sha256'] or c.digest(expected) != version[key + '_sha256']:
                raise ValueError(f'Partch {key} disagrees with its source')
    except (KeyError, TypeError) as exc:
        raise ValueError('incomplete Partch version') from exc
    return spec['partch']


PARTCH_DECLARATIONS = (
    'partch_degrees', 'partch_projection', 'partch_durations', 'partch_seven_limit',
    'partch_progression', 'partch_motion', 'partch_endpoints', 'partch_root_positions', 'partch_upper_steps',
)


def partch_certificate(version: dict) -> dict:
    native = verify_partch(version)
    score = version['score']
    degrees = [[event['source']['degree'] for event in voice] for voice in score['voices']]
    rows = ',\n  '.join(
        f"⟨{row['root']}, {row['index']}, {', '.join(map(str, row['pitches']))}, NNRat.divNat {n} {d}⟩"
        for row, (n, d) in zip(native['rows'], native['durations'], strict=True))
    source = f'''import Core.Time
open Musiclib.Core
namespace ComposerProof
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def certifiedScore : Score := {c.lean_score_literal(score)}
def scoreDegrees : List (List Nat) := {degrees}

structure PartchChord where
  root : Nat
  shape : Nat
  soprano : Nat
  alto : Nat
  tenor : Nat
  bass : Nat
  duration : Duration

def chords : List PartchChord := [
  {rows}]

def parts : List (PartchChord → Nat) :=
  [PartchChord.soprano, PartchChord.alto, PartchChord.tenor, PartchChord.bass]

def ranges : List (Nat × Nat) := {list(_DOMAINS)}
def roots : List Nat := {list(_ROOTS)}
def intervals : List Nat := {list(_PROGRESSIONS)}
def links := chords.zip chords.tail

def inRange (c : PartchChord) : Bool :=
  decide (c.soprano > c.alto ∧ c.alto > c.tenor ∧ c.tenor > c.bass) &&
  (parts.zip ranges).all (fun p ↦ decide (p.2.1 ≤ p.1 c ∧ p.1 c ≤ p.2.2))

theorem partch_degrees :
    scoreDegrees = parts.map (fun part ↦ chords.map part) ∧
    chords.all inRange = true := by decide +kernel

def midiKey : Event → Int
  | .note p _ => p.chromatic
  | .rest _ => -1

theorem partch_projection :
    certifiedScore.voices.map (fun v ↦ v.events.map midiKey) =
      scoreDegrees.map (fun ds ↦ ds.map (fun d ↦ Int.ofNat ((d + 3) / 6))) := by decide +kernel

theorem partch_durations :
    chords.all (fun c ↦ decide (0 < c.duration)) = true ∧
    certifiedScore.voices.all (fun v ↦
      decide (v.events.map Event.duration = chords.map PartchChord.duration)) = true := by decide +kernel

def sevenLimit (c : PartchChord) : Bool :=
  let pcs := parts.map (fun part ↦ (part c + 72 - c.root) % 72)
  roots.contains c.root &&
    ((c.shape == 1 && ({list(_CHORDS[0])} : List Nat).all (fun n ↦ pcs.contains n)) ||
     (c.shape == 2 && ({list(_CHORDS[1])} : List Nat).all (fun n ↦ pcs.contains n)))

theorem partch_seven_limit : chords.all sevenLimit = true := by decide +kernel

theorem partch_progression :
    2 ≤ chords.length ∧ chords.length ≤ 39 ∧
    (chords.tail.map (fun c ↦ (c.root, c.shape))).Nodup ∧
    links.all (fun p ↦ intervals.contains ((p.2.root + 72 - p.1.root) % 72)) = true := by decide +kernel

def grounded (c : PartchChord) : Bool := c.bass % 72 == c.root

def distance (a b : Nat) : Nat := (a - b) + (b - a)

def validMotion (a b : PartchChord) : Bool :=
  parts.all (fun part ↦ decide (distance (part a) (part b) ≤ 42)) &&
    (decide (distance a.bass b.bass ≤ 12) || grounded b)

theorem partch_motion :
    links.all (fun p ↦ validMotion p.1 p.2) = true := by decide +kernel

def endpoints : Bool :=
  match chords.head?, chords.getLast? with
  | some a, some b =>
    a.root == 0 && b.root == 0 && grounded a && grounded b && a.shape == b.shape
  | _, _ => false

theorem partch_endpoints : endpoints = true := by decide +kernel

theorem partch_root_positions :
    (chords.filter grounded).length = {native['root_positions']} := by decide +kernel

def steps (part : PartchChord → Nat) : Nat :=
  (links.filter (fun p ↦ decide (distance (part p.1) (part p.2) ≤ 12))).length

theorem partch_upper_steps :
    (parts.take 3).map steps = {native['upper_steps']} := by decide +kernel
end ComposerProof
'''
    scope = dict(score=['degrees_72edo', 'voice_ranges_and_order', 'projection_12edo_nearest_ties_up',
                        'exact_durations', 'seven_limit_shapes', 'root_progression', 'distinct_chords_after_first',
                        'voice_motion', 'endpoints', 'root_positions', 'upper_steps'],
                 projected=[], python_only=['floating_point_hz', 'exchange_error_cents'], uncovered=['audio'])
    return dict(source=source, expected=list(PARTCH_DECLARATIONS), source_sha256=c.digest(source),
                status='source_generated', score_sha256=version['score_sha256'], spec_sha256=version['spec_sha256'],
                scope=scope)


def rewrite_partch(project: dict, start: int, end: int, *, fixed: list[list[int | None]] | None = None,
                   min_root_positions: int = 0, min_steps: int = 0, require_change: bool = True) -> dict:
    parent = c.current(project)
    native = verify_partch(parent)
    rows = native['rows']
    if type(start) is not int or type(end) is not int or not 0 <= start < end <= len(rows):
        raise ValueError('invalid Partch chord window')
    if type(require_change) is not bool:
        raise ValueError('require_change must be a boolean')
    original = [row['pitches'] for row in rows]
    pins = original.copy()
    pins[start:end] = _fixed_degrees(fixed, end - start)
    solved = partch_progression(count=len(rows), min_root_positions=min_root_positions, min_steps=min_steps,
                                fixed=pins, exclude=original if require_change else None)
    if not solved:
        raise ValueError('no solution for Partch rewrite')
    rewritten = rows[:start] + solved[start:end] + rows[end:]
    score, spec = _partch_data(rewritten, native['durations'], c.tempo(parent))
    writable = [dict(event_id=event['id']) for line in parent['score']['voices'] for event in line[start:end]]
    return c.rewrite(project, score, spec=spec, writable=writable, operation='rewrite_partch')


def render_partch(version: dict, output: str | Path) -> dict:
    native = verify_partch(version)
    bpm = c.tempo(version)
    output = Path(output)
    output.mkdir(parents=True, exist_ok=True)
    rate = native_audio.RATE
    tracks, pitches = [], []
    for number, line in enumerate(version['score']['voices'], 1):
        path = output / f'native-{number}.wav'
        samples = array('h')
        targets = []
        for a, b, event in c._time_voice(line):
            start, end = round(a * 60 * rate / bpm), round(b * 60 * rate / bpm)
            source = event['source']
            hz = source['hz']
            length = end - start
            if length <= 256:
                raise ValueError('Partch note too short for frequency measurement')
            targets.append(dict(event_id=event['id'], start=start, end=end, degree=source['degree'],
                                target_hz=hz, exchange_error_cents=source['exchange_error_cents']))
            samples.extend(round(8000 * math.sin(2 * math.pi * hz * i / rate) * min(1, i / 128, (length - 1 - i) / 128))
                           for i in range(length))
        native_audio.write_pcm(path, samples)
        for item in targets:
            measured = native_audio.measure(path, item['start'] + 128, item['end'] - 128)
            error = 1200 * math.log2(measured / item['target_hz'])
            if abs(error) > 1:
                raise ValueError('native Partch pitch error exceeds one cent')
            pitches.append(dict(item, measured_hz=measured, error_cents=error))
        tracks.append(samples)
    mix = output / 'native-mix.wav'
    native_audio.write_pcm(mix, map(sum, zip(*tracks, strict=True)))
    return dict(mix=mix.name, sample_rate=rate, pitches=pitches, projection=native['projection'],
                sha256=sha256(mix.read_bytes()).hexdigest())
