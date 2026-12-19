from . import composer as c
from .generator_check import derivations, midi
from .generator_harmony import (_diatonic, _suspension_events, cadence_ok, connects, harmony_parts,
                                resolution, suspension_slots, track)
from .generator_plan import boundary, part_downbeats, q, scale, section_bars
from .generator_structure import contour_constraints, phrase_rows, section_span, texture_constraints


def _dur(t):
    t = q(t)
    return f'(NNRat.divNat {t.numerator} {t.denominator})'


def _bool(x):
    return str(bool(x)).lower()


def _voice(data, name):
    return f'certifiedScore.voices[{data["names"].index(name)}]'


def harmonic_voices(data):
    if 'drum_parts' not in data:
        return 'certifiedScore.voices.dropLast' if 'pedal_bass' in data else 'certifiedScore.voices'
    return '[' + ', '.join(_voice(data,p) for p in harmony_parts(data)) + ']'


def _window(data, name, section):
    a, b = section_span(data, section)
    return f'{_dur(a)} {_dur(b)} {_voice(data, name)}'


def _hard(data):
    for bar in range(data['bars']):
        for part in data['names']:
            for entry, rows in derivations(data, part, bar):
                if entry['hard']:
                    yield part, bar, entry, rows


def _change_pairs(data):
    players = data.get('ensemble',{})
    delays = {row['player']:row['change_ms'] for row in players.values() if 'change_ms' in row}
    if not delays:
        return
    for i,p in enumerate(data['names']):
        left = players[p]
        player = left['player']
        if player not in delays:
            continue
        for j in range(i+1,len(data['names'])):
            right = players[data['names'][j]]
            if right['player']==player and left['instrument']!=right['instrument']:
                yield f'switch_{i}_{j}',i,j,delays[player]


def relative_events(data):
    if data['version'] < 2:
        return
    for i, part in enumerate(data['names']):
        items = data['lines'].get(part, [])
        if not any('direction' in e.get('relative', {}) for e in items):
            continue
        for j, (a,b,e) in enumerate(c._time_voice(items)):
            if 'relative' in e:
                yield f'relative_{i}_{j}', part, j, a, b, e['relative']


def _relative_checks(data, score, report, events):
    from .generator_harmony import local_key, slot
    from .generator_plan import Relative
    for name, part, j, a, b, cfg in events:
        rel = Relative(**cfg)
        voice = _voice(data, part)
        line = c._time_voice(score['voices'][data['names'].index(part)])
        key = midi(line[j][2]) if j < len(line) and line[j][:2] == (a,b) else None
        if rel.reference == 'previous':
            previous = next((midi(e) for _,_,e in reversed(line[:j]) if e['pitch']), None)
            step = rel.direction * rel.value
            ok = key is not None and previous is not None and key - previous == step
            check = (f'(((timeline {voice}).take {j}).filterMap eventKey).getLast?.any '
                     f'(fun p ↦ decide (k - p = ({step})))')
        else:
            choices = (scale(local_key(data,a)) if rel.reference == 'degree'
                       else report['harmony'][slot(data,a)]['chord'])
            ok = key is not None and rel.matches(key, choices)
            check = (f'let x : Int := ({rel.direction}) * (k - ({rel.offset})); '
                     f'decide (0 ≤ x ∧ x ≤ 127) && ({list(choices)} : List Int)[{rel.value-1}]?.any '
                     '(fun p ↦ decide (x % 12 = p))')
        expr = (f'((timeline {voice})[{j}]? : Option TimedEvent).any (fun e ↦ '
                f'decide (e.start = {_dur(a)} ∧ e.stop = {_dur(b)}) && '
                f'(eventKey e).any (fun k ↦ {check}))')
        yield name, expr, ok


def declarations(data, fingerings=None):
    if data['version'] < 2:
        return []
    names = [f'grammar_{i}' for i, _ in enumerate(_hard(data))]
    names.extend(name for name, *_ in relative_events(data))
    names.extend(name for name, *_ in part_downbeats(data))
    if 'first_species' in data:
        names.append('first_species')
    names.extend(f'workload_{i}' for i, _ in enumerate(data.get('workloads', {})))
    names.extend(f'fingering_{i}' for i, player in enumerate(data.get('fingerings', {}))
                 if fingerings is None or fingerings[player]['status'] == 'feasible')
    names.extend(f'lyric_onsets_{i}' for i, part in enumerate(data['names']) if part in data.get('lyrics', {}))
    names.extend(f'density_{i}' for i,_ in enumerate(data.get('densities', [])))
    if 'media' in data:
        names.extend(f'frame_{i}' for i,_ in enumerate(data['media']['cues']))
        names.extend(f'transition_{i}' for i,_ in enumerate(data['media']['edges']))
        if data['media'].get('check_players'):
            names.extend('path_' + name for name, *_ in _change_pairs(data))
            names.extend(f'path_workload_{i}' for i, _ in enumerate(data.get('workloads', {})))
            names.extend(['path_boundary', 'path_breath', 'path_playability'])
    if data.get('window_proof')==1:
        names.extend(f'layers_{i}' for i,_ in enumerate(data.get('layers',[])))
        if 'ensemble' in data:
            names.extend(f'player_{i}' for i,_ in enumerate(data['names']))
            names.extend(name for name,_,_,_ in _change_pairs(data))
    for label in ('phrase', 'contour', 'texture'):
        names.extend(f'{label}_{i}' for i, _ in enumerate(data.get(label + 's', [])))
    names.extend(f'pattern_{i}' for i, e in enumerate(data.get('textures', [])) if e['pattern'])
    names.extend(f'section_cadence_{i}' for i, _ in enumerate(data.get('section_cadences', {})))
    if 'track' in data and not data['chorale'] and not data.get('lead_sheet'):
        indices = [data['names'].index(p) for p in harmony_parts(data)]
        if 'pedal_bass' in data:
            names.append('pedal_bass')
        suspensions = suspension_slots(data)
        for i in range(1, len(data['track'])):
            if data['functional']:
                names.append(f'function_{i}')
            if i in suspensions:
                names.append(f'suspension_{i}_{data["names"].index(suspensions[i])}')
            names.extend(f'resolution_{i}_{j}' for j in indices)
        if data['cadence']:
            names.append('cadence')
    return names


_WINDOWS = '''
structure ContextSpan where
  first : Duration
  last : Duration
  tones : List Int
  scalePcs : List Int
  bass : Int

def inWindow (t u : Duration) (v : Voice) : List TimedEvent :=
  (timeline v).filter fun e ↦ decide (t < e.stop ∧ e.start < u)

def onsets (t u : Duration) (v : Voice) : List TimedEvent :=
  (timeline v).filter fun e ↦ decide (t ≤ e.start ∧ e.start < u)

def eventKey (e : TimedEvent) := e.pitch.map SpelledPitch.chromatic

def returnEvents (byPitch byTime : Bool) (shift : Int) (t u : Duration) (v : Voice) :=
  (inWindow t u v).map fun e ↦
    ((eventKey e).map (fun k ↦ if byPitch then k + shift else 0),
     if byTime then min u e.stop - max t e.start else 0)
'''

_STRUCTURE = '''
def contextAt (t : Duration) :=
  contexts.find? fun s ↦ decide (s.first ≤ t ∧ t < s.last)

inductive Role where
  | chord | scale | approach | rest | colour | anyNote

def acceptsLeaf (direction : Int) (steps colours : List Int)
    (role : Role) (e : TimedEvent) (tail : List TimedEvent) : Bool :=
  match role, eventKey e with
  | .rest, none => true
  | .rest, some _ | _, none => false
  | .chord, some k => (contextAt e.start).any (fun s ↦ s.tones.contains (k % 12))
  | .scale, some k => (contextAt e.start).any (fun s ↦ s.scalePcs.contains (k % 12))
  | .approach, some k =>
    (tail.filterMap eventKey).head?.any fun n ↦ steps.contains ((n - k) * direction)
  | .colour, some k => colours.contains (k % 12)
  | .anyNote, some _ => true

def derives (dir : Int) (steps colours : List Int) :
    List TimedEvent → List (Role × Duration) → Bool
  | [], [] => true
  | e :: es, (r,d) :: rs =>
    decide (e.event.duration = d) && acceptsLeaf dir steps colours r e es &&
      derives dir steps colours es rs
  | _, _ => false

def checkGrammar (t u : Duration) (v : Voice) (dir : Int) (steps colours : List Int)
    (rows : List (List (Role × Duration))) : Bool :=
  let es := inWindow t u v
  es.head?.any (fun e ↦ decide (e.start = t)) &&
    es.getLast?.any (fun e ↦ decide (e.stop = u)) && rows.any (derives dir steps colours es)

def checkContour (t u : Duration) (v : Voice) (peak : Option Duration)
    (ending : Option Nat) : Bool :=
  let notes := (onsets t u v).filterMap fun e ↦ (eventKey e).map fun k ↦ (e.start, k)
  let top := match peak with
    | none => true
    | some a => notes.any fun x ↦ decide (x.1 = a) && notes.all fun y ↦
        decide (x.1 = y.1 ∨ y.2 < x.2)
  top && notes.getLast?.any fun last ↦ match ending with
    | none => true
    | some d => (contextAt last.1).any fun s ↦ s.scalePcs[d]? == some (last.2 % 12)

inductive TextureRole where
  | melody | bass | accompaniment | silent

def textureOK (t u : Duration) (v : Voice) (role : TextureRole) : Bool :=
  let row := (inWindow t u v).filter fun e ↦ e.pitch.isSome
  match role with
  | .silent => row.isEmpty
  | .accompaniment => !row.isEmpty
  | _ => !row.isEmpty && row.all fun e ↦ (eventKey e).any fun k ↦
    let a := max t e.start
    let b := min u e.stop
    let extreme := certifiedScore.voices.all fun other ↦
      ((inWindow a b other).filterMap eventKey).all fun n ↦ match role with
        | .melody => decide (k ≥ n)
        | _ => decide (k ≤ n)
    extreme && match role with
      | .bass => contexts.all fun h ↦
          if a < h.last ∧ h.first < b then k % 12 == h.bass else true
      | _ => true

def patternOK (t u : Duration) (v : Voice) (d : Duration) (order : List Nat) : Bool :=
  let es := inWindow t u v
  es.head?.any (fun e ↦ decide (e.start = t)) && es.length == order.length &&
    (es.zip order).all fun ⟨e,n⟩ ↦ decide (e.event.duration = d) && match n, eventKey e with
      | 0, none => true
      | j+1, some k => (contextAt e.start).any fun h ↦ h.tones[j]? == some (k % 12)
      | _, _ => false
'''

_HARMONY = '''
def atBoundary (t : Duration) (left : Bool) (v : Voice) : Option SpelledPitch := do
  let e ← (timeline v).find? fun e ↦
    if left then decide (e.start < t ∧ t ≤ e.stop) else decide (e.start ≤ t ∧ t < e.stop)
  e.pitch

def pc (p : SpelledPitch) := p.chromatic % 12

def seventhOf (a : Harmony.Analysis) := (a.kind.tertian? a.key).bind Harmony.Chord.seventh

def fullChord (a : Harmony.Analysis) (count : Nat) : List Int :=
  let base := (a.kind.tones a.key).map pc
  let extra := match a.kind with
    | .natural d _ => [8,10,12].map fun n ↦ pc (Harmony.scalePitch a.key (d.val + n))
    | _ => match a.kind.target? a.key with
      | none => []
      | some p => [9,0,4].map fun n ↦ (pc p + n) % 12
  base ++ extra.take (count - 4)

def anchorOK (a : Harmony.Analysis) (t : Duration) : Bool :=
  let keys := (certifiedScore.voices.filterMap (atBoundary t false)).map SpelledPitch.chromatic
  (a.kind.bass? a.key a.inversion).any fun bass ↦ keys.any fun k ↦
    k % 12 == pc bass && keys.all (fun n ↦ decide (k ≤ n))

def progressionOK (a b : Harmony.Analysis) (s t : Duration) : Bool :=
  anchorOK a s && anchorOK b t &&
  if Harmony.sameKey a.key b.key then Harmony.connects a b
  else a.valid && b.valid && match a.kind, b.kind with
    | .applied _ _, .applied _ _ => false
    | .applied _ _, _ => (a.kind.target? a.key).any fun target ↦
        (b.kind.tones b.key).head?.any fun root ↦ pc target == pc root
    | _, _ => true

def boundaryOK (a b : Harmony.Analysis) (t : Duration) (v : Voice) : Bool :=
  match atBoundary t true v with
  | none => true
  | some x =>
    let target := a.kind.target? a.key
    let leading := target.any fun p ↦ (x.chromatic + 1) % 12 == pc p
    let seventh := (seventhOf a).any fun p ↦ pc p == pc x
    let tonic := pc a.key.tonic == pc x
    let altered := a.sixFour && (tonic || pc (Harmony.scalePitch a.key 2) == pc x)
    match atBoundary t false v with
    | none => !(leading || seventh || altered)
    | some y =>
      let m : Harmony.Motion := ⟨x,y⟩
      let down := decide (-2 ≤ m.delta ∧ m.delta ≤ -1)
      if leading then
        let held := (b.kind.target? b.key).any fun z ↦
          m.delta == 0 && target.any (fun p ↦ pc p == pc z)
        if target.any (fun p ↦ Harmony.sameSpelling (Harmony.offset p 6 11) x) &&
            (m.delta != 1 || target.any (fun p ↦ Harmony.sameSpelling p y)) && !held then
          Harmony.leadingResolution a b m
        else m.delta == 1 || held
      else if seventh then
        let held := (seventhOf b).any fun p ↦ m.delta == 0 && pc x == pc p
        if (seventhOf a).any (Harmony.sameSpelling x) && (!down || m.stepDown) && !held then
          Harmony.seventhResolution a b m
        else down || held
      else if altered then
        let dest := if tonic then Harmony.offset a.key.tonic 6 11 else Harmony.offset a.key.tonic 1 2
        let src := if tonic then a.key.tonic else Harmony.scalePitch a.key 2
        if Harmony.sameSpelling src x && Harmony.sameSpelling dest y && m.stepDown then
          Harmony.alteredResolution a m
        else down && pc y == pc dest
      else true

def cadenceOK (form : Harmony.Cadence) (a b : Harmony.Analysis) (t : Duration)
    (soprano : Voice) : Bool :=
  (atBoundary t false soprano).any fun p ↦
    (b.kind.tones b.key).any fun x ↦ pc x == pc p && Harmony.cadence form a b x
'''


_SUSPENSION = '''
def suspensionRelease? (a b : Harmony.Analysis) (t u : Duration) (v : Voice) : Option Duration := do
  let e ← (timeline v).find? fun e ↦ decide (e.start < t ∧ t < e.stop ∧ e.stop < u)
  let x ← e.pitch
  let y ← atBoundary e.stop false v
  let m : Harmony.Motion := ⟨x, y⟩
  let tones := (b.kind.tones b.key).map pc
  if ((a.kind.tones a.key).map pc).contains (pc x) && !(tones.contains (pc x)) &&
      tones.contains (pc y) && m.stepDown then
    return e.stop
  else none
'''


def suspension_at(line, t, stop, a, b):
    events = [(l, r, e if e['pitch'] else None) for l, r, e in line]
    _, held, end, target = _suspension_events(events, t, stop)
    if not held or not target:
        return held, target, None
    x, y = midi(held), midi(target)
    valid = (x % 12 in a['tones'] and x % 12 not in b['tones'] and y % 12 in b['tones']
             and x - y in (1, 2) and _diatonic(held['pitch']) - _diatonic(target['pitch']) == 1)
    return held, target, end if valid else None


def _grammar_expr(window, cfg, rows):
    roles = dict(C='chord', S='scale', A='approach', R='rest', L='colour', X='anyNote')
    choices = ['[' + ', '.join(f'(.{roles[r]}, {_dur(d)})' for r, d in row['events']) + ']'
               for row in rows]
    return (f'checkGrammar {window} ({cfg["direction"]}) {cfg["distance"]} {cfg["colours"]} '
            f'[{", ".join(choices)}]')


def _structure(data, score, report):
    records = iter(row for row in report['grammar'] if row['hard'] and 'bar' in row)
    indexed: dict[tuple[str, int], list[bool]] = {(p, bar): [] for p in data['names'] for bar in range(data['bars'])}
    for row in records:
        indexed[row['part'], row['bar']].append(bool(row['matches']))
    for i, (part, bar, entry, rows) in enumerate(_hard(data)):
        w = f'{_dur(boundary(data, bar))} {_dur(boundary(data, bar+1))} {_voice(data, part)}'
        matches = indexed[part, bar]
        yield f'grammar_{i}', _grammar_expr(w, entry['grammar'], rows), bool(matches) and matches.pop(0)
    for i, entry in enumerate(data.get('phrases', [])):
        w = _window(data, entry['part'], entry['section'])
        expr = _grammar_expr(w, entry['grammar'], phrase_rows(data, entry))
        yield f'phrase_{i}', expr, bool(report['grammar'][i]['matches'])
    timeline = {p: [(a,b,'p:'+e['id'] if midi(e) is not None else None) for a,b,e in c._time_voice(line)]
                for p,line in zip(data['names'], score['voices'], strict=True)}
    values = {'p:'+e['id']: midi(e) for line in score['voices'] for e in line}
    values.update({f'h:{i}': row['symbol'] for i,row in enumerate(report['harmony'])})

    def valid(constraints, item):
        return all(test(*(values[x] for x in names)) for _, names, test in constraints(data, timeline, [item]))

    for i, entry in enumerate(data.get('contours', [])):
        w = _window(data, entry['part'], entry['section'])
        peak = 'none' if entry['peak'] is None else f'(some {_dur(entry["peak"])})'
        ending = 'none' if entry['ending'] is None else f'(some {entry["ending"]-1})'
        yield f'contour_{i}', f'checkContour {w} {peak} {ending}', valid(contour_constraints, entry)
    for i, entry in enumerate(data.get('textures', [])):
        p, section = entry['part'], entry['section']
        w = _window(data, p, section)
        yield f'texture_{i}', f'textureOK {w} .{entry["role"]}', valid(texture_constraints, entry)
        order = entry['pattern']
        if not order:
            continue
        bars = section_bars(data, section)
        exprs = []
        for bar in bars:
            start, stop = boundary(data, bar), boundary(data, bar+1)
            exprs.append(f'patternOK {_dur(start)} {_dur(stop)} {_voice(data,p)} '
                         f'{_dur((stop-start)/len(order))} {order}')
        ok = not any(v['kind'] == 'pattern' and v['part'] == p and
                     v['bar'] in bars for v in report['violations'])
        yield f'pattern_{i}', ' && '.join(exprs), ok


def _harmony(data, score, report):
    analyses = [r['analysis'] for r in report['harmony']]
    indices = [data['names'].index(p) for p in harmony_parts(data)]
    lines = {j:c._time_voice(score['voices'][j]) for j in indices}
    if 'pedal_bass' in data:
        pedal = c._time_voice(score['voices'][-1])
        key = midi(pedal[0][2]) if len(pedal)==1 else None
        last = len(analyses)-1
        ok = (key is not None and pedal[0][1]==boundary(data,data['bars'])
              and key%12 == report['harmony'][0]['chord'][0] and key%12 in report['harmony'][last]['chord']
              and all(midi(e) is None or key<=midi(e) for line in lines.values() for _,_,e in line))
        yield 'pedal_bass', (f'pedalOK {_voice(data,data["pedal_bass"])} analysis0 '
                             f'(fullChord analysis{last} {len(report["harmony"][last]["chord"])})'), ok
    suspensions = suspension_slots(data)
    for i, (a,b) in enumerate(zip(analyses, analyses[1:]), 1):
        t = q(data['track'][i]['start'])
        pair = f'analysis{i-1} analysis{i}'
        if data['functional']:
            s = _dur(data['track'][i-1]['start'])
            anchors = all(r['bass'] is not None and r['bass'] % 12 == r['analysis']['bass']
                          for r in report['harmony'][i-1:i+1])
            yield f'function_{i}', f'progressionOK {pair} {s} {_dur(t)}', anchors and connects(a,b)
        for j, line in lines.items():
            left = next((midi(e) for l,r,e in line if l < t <= r), None)
            right = next((midi(e) for l,r,e in line if l <= t < r), None)
            if data['names'][j] == suspensions.get(i):
                stop = q(data['track'][i]['end'])
                held, target, release = suspension_at(line, t, stop, a, b)
                yield f'suspension_{i}_{j}', f'release{i}.isSome', release is not None
                ok = release is not None and resolution(a, b, midi(held), midi(target), data['version'])
                expr = f'release{i}.any (fun r ↦ boundaryOK {pair} r certifiedScore.voices[{j}])'
            else:
                ok = left is None or resolution(a, b, left, right, data['version'])
                expr = f'boundaryOK {pair} {_dur(t)} certifiedScore.voices[{j}]'
            yield f'resolution_{i}_{j}', expr, ok
            if j == indices[0] and data['cadence'] and i == len(analyses)-1:
                expr = f'cadenceOK .{data["cadence"]} {pair} {_dur(t)} certifiedScore.voices[{j}]'
                yield 'cadence', expr, right is not None and cadence_ok(data['cadence'], a, b, right)


_PART_CHECKS = '''
def playerOK (lo hi : Int) (v : Voice) : Bool :=
  let keys := (timeline v).filterMap eventKey
  !keys.isEmpty && keys.all fun k ↦ decide (lo ≤ k ∧ k ≤ hi)

def layersOK (a b : Duration) (lo hi : Nat) (vs : List Voice) : Bool :=
  let changes := vs.flatMap fun v ↦ (timeline v).flatMap fun e ↦ [e.start,e.stop]
  (a :: changes).all fun t ↦
    if a ≤ t ∧ t < b then
      let active := vs.filter fun v ↦ (timeline v).any fun e ↦
        e.pitch.isSome && decide (e.start ≤ t ∧ t < e.stop)
      decide (lo ≤ active.length ∧ active.length ≤ hi)
    else true
'''


_CHANGES = '''
def switchOK (clock : List (Duration × Duration)) (gap : Duration) (x y : Voice) : Bool :=
  let atTime := fun t : Duration ↦ (clock.find? (fun p ↦ decide (p.1 = t))).map Prod.snd
  let before := fun a b : Duration ↦
    (atTime a).any fun u ↦ (atTime b).any fun v ↦ decide (u + gap ≤ v)
  (timeline x).all fun a ↦ (timeline y).all fun b ↦
    a.pitch.isNone || b.pitch.isNone || before a.stop b.start || before b.stop a.start
'''


_WORKLOAD = '''
def workloadOK (clock : List (Duration × Duration)) (width limit : Duration) (vs : List Voice) : Bool :=
  let notes := (vs.flatMap timeline).filter fun e ↦ e.pitch.isSome
  let cells := (clock.zip (clock.drop 1)).filter fun (p,q) ↦
    notes.any fun e ↦ decide (e.start ≤ p.1 ∧ q.1 ≤ e.stop)
  cells.all fun (_,last) ↦
    let left := last.2 - width
    let elapsed := cells.foldl (fun total (p,q) ↦
      total + (min last.2 q.2 - max left p.2)) (0 : Duration)
    decide (elapsed ≤ limit)
'''


_FINGERING = '''
structure StringSetup where
  tuning : List Int
  positions : List Nat
  offsets : List Nat
  compass : Instruments.Band
  capacity : Nat
  maxStopped : Nat
  shift : Duration

structure StringStop where
  course : Nat
  position : Nat
  finger : Nat
  fret : Nat

def stringMatches (cfg : StringSetup) (n : Instruments.Note) (s : StringStop) : Bool :=
  let key := n.pitch.chromatic
  decide (n.start < n.stop ∧ cfg.compass.contains key ∧ 0 < s.course) &&
  (cfg.tuning[s.course - 1]?).any fun root ↦
    decide (key = root + s.fret) &&
    if s.finger = 0 then decide (s.position = 0 ∧ s.fret = 0)
    else cfg.positions.contains s.position && (cfg.offsets[s.finger - 1]?).any fun d ↦
      decide (0 < s.position ∧ s.fret = s.position + d)

def stringTogether (cfg : StringSetup) (x y : Instruments.Note × StringStop) : Bool :=
  let (a, u) := x
  let (b, v) := y
  let stopped := u.finger != 0 && v.finger != 0
  let travel : Nat → Duration := fun d ↦ if d = 0 then 0 else cfg.shift
  let span := cfg.offsets.getLast?.getD 0
  (!stopped || decide (Instruments.Strings.Shift travel a b u.position v.position)) &&
    (decide (¬ a.overlaps b) || (u.course != v.course &&
      (!stopped || (u.finger != v.finger && decide (Instruments.within span u.fret v.fret)))))

def fingeringOK (cfg : StringSetup) (clock : List (Duration × Duration))
    (vs : List Voice) (stops : List StringStop) : Bool :=
  let atTime := fun t : Duration ↦ (clock.find? (fun p ↦ decide (p.1 = t))).map Prod.snd
  let ns := Instruments.notes ⟨vs⟩
  let timed : List Instruments.Note := ns.filterMap fun n ↦ do
    let a ← atTime n.start
    let b ← atTime n.stop
    return { n with start := a, stop := b }
  let rows := timed.zip stops
  !ns.isEmpty && decide (ns.length = timed.length ∧ ns.length = stops.length) &&
    decide (rows.Pairwise (fun x y ↦ stringTogether cfg x y = true)) &&
    rows.all fun (n, s) ↦
      let held := rows.filter fun r ↦ decide (r.1.active n.start)
      let stopped := held.filter fun r ↦ r.2.finger != 0
      stringMatches cfg n s &&
        decide (held.length ≤ cfg.capacity ∧ stopped.length ≤ cfg.maxStopped)
'''


def _fingering_checks(data, score, report):
    from .ensemble import performance_times
    from .string_fingering import _instrument
    lines = {p: c._time_voice(v) for p, v in zip(data['names'], score['voices'], strict=True)}
    clock = performance_times(data, lines)
    for i, (player, cfg) in enumerate(data['fingerings'].items()):
        result = report['fingerings'][player]
        if result['status'] != 'feasible':
            continue
        parts, model = _instrument(data, player)
        names = [p for p in data['names'] if p in parts]
        voices = ', '.join(_voice(data, p) for p in names)
        notes = [(a, b, e) for p in names for a, b, e in lines[p] if e['pitch'] is not None]
        points = sorted({t for a, b, _ in notes for t in (a, b)})
        mapping = ', '.join(f'({_dur(t)}, {_dur(clock[t] * 1000)})' for t in points)
        stops = []
        for _, _, event in notes:
            row = result['assignment'][event['id']]
            course, pos, finger = row['string'], row['position'], row['finger']
            fret = midi(event) - cfg['tuning'][course - 1]
            stops.append(f'⟨{course}, {pos}, {finger}, {fret}⟩')
        lo, hi = model['range']
        setup = (f'⟨{list(cfg["tuning"])}, {list(cfg["positions"])}, {list(cfg["finger_offsets"])}, ⟨{lo}, {hi}⟩, '
                 f'{model["polyphony"]}, {cfg["max_stopped"]}, {_dur(cfg["shift_ms"])}⟩')
        expr = f'fingeringOK {setup} [{mapping}] [{voices}] [{", ".join(stops)}]'
        yield f'fingering_{i}', expr, True


def _workload_checks(data, score, report):
    from .ensemble import performance_times
    lines = {p: c._time_voice(v) for p, v in zip(data['names'], score['voices'], strict=True)}
    clock = performance_times(data, lines)
    for i, (player, cfg) in enumerate(data['workloads'].items()):
        parts = [p for p in data['names'] if data['ensemble'][p]['player'] == player]
        points = sorted({t for p in parts for a, b, _ in lines[p] for t in (a, b)})
        mapping = ', '.join(f'({_dur(t)}, {_dur(clock[t])})' for t in points)
        voices = ', '.join(_voice(data, p) for p in parts)
        width, limit = (q(cfg[k])/1000 for k in ('window_ms', 'max_active_ms'))
        expr = f'workloadOK [{mapping}] {_dur(width)} {_dur(limit)} [{voices}]'
        yield f'workload_{i}', expr, report['workloads'][player]['valid']


def _change_checks(data,score,report):
    pairs = list(_change_pairs(data))
    if not pairs:
        return
    lines = [c._time_voice(v) for v in score['voices']]
    performed = {e['id']:e for e in report['performance']}
    clock = {}
    for line in lines:
        for a,b,e in line:
            event = performed[e['id']]
            clock[a],clock[b] = q(event['start']),q(event['stop'])
    for name,i,j,ms in pairs:
        active = [[(a,b) for a,b,e in lines[k] if e['pitch'] is not None] for k in (i,j)]
        gap = q(ms)/1000
        ok = all(clock[b]+gap<=clock[t] or clock[u]+gap<=clock[a]
                 for a,b in active[0] for t,u in active[1])
        points = sorted({t for line in active for event in line for t in event})
        mapping = ', '.join(f'({_dur(t)}, {_dur(clock[t])})' for t in points)
        expr = f'switchOK [{mapping}] {_dur(gap)} certifiedScore.voices[{i}] certifiedScore.voices[{j}]'
        yield name,expr,ok


_PATH_CHANGES = '''
def pathTime (t : Duration) : Option Duration :=
  (pathClock.find? (fun p ↦ decide (p.1 = t))).map Prod.snd

def pathNotes (v : Voice) (offset : Duration) :
    List (Duration × Duration) → Option (List (Duration × Duration))
  | [] => some []
  | (a,b) :: steps => do
    let start ← pathTime a
    let finish ← pathTime b
    let notes := (inWindow a b v).filter fun e ↦ e.pitch.isSome
    let spans ← notes.mapM fun e ↦ do
      guard (decide (a ≤ e.start ∧ e.stop ≤ b))
      let x ← pathTime e.start
      let y ← pathTime e.stop
      return (offset + (x - start), offset + (y - start))
    let tail ← pathNotes v (offset + (finish - start)) steps
    return spans ++ tail

def pathSwitchOK (gap : Duration) (x y : Voice) : Bool :=
  (pathNotes x 0 pathSections).any fun xs ↦ (pathNotes y 0 pathSections).any fun ys ↦
    xs.all fun a ↦ ys.all fun b ↦ decide (a.2 + gap ≤ b.1 ∨ b.2 + gap ≤ a.1)
'''


_PATH_SORT = '''
def pathInsert (t : Duration) : List Duration → List Duration
  | [] => [t]
  | x :: xs => if t ≤ x then t :: x :: xs else x :: pathInsert t xs

def pathSort : List Duration → List Duration
  | [] => []
  | x :: xs => pathInsert x (pathSort xs)
'''

_PATH_LOAD_CHECK = '''
def pathWorkloadOK (width limit : Duration) (vs : List Voice) : Bool :=
  (vs.mapM fun v ↦ pathNotes v 0 pathSections).any fun rows ↦
    let notes := rows.flatten
    let cuts := {cuts}
    let cells := (cuts.zip (cuts.drop 1)).filter fun (a,b) ↦
      decide (a < b) && notes.any fun e ↦ decide (e.1 ≤ a ∧ b ≤ e.2)
    cells.all fun (_,last) ↦
      let left := last - width
      let elapsed := cells.foldl (fun total (a,b) ↦
        total + (min last b - max left a)) (0 : Duration)
      decide (elapsed ≤ limit)
'''

_PATH_WORKLOAD = _PATH_SORT + _PATH_LOAD_CHECK.format(cuts='pathSort (notes.flatMap fun p ↦ [p.1, p.2])')
_PATH_WORKLOAD_V1 = _PATH_LOAD_CHECK.format(
    cuts='(notes.flatMap fun p ↦ [p.1, p.2]).mergeSort (fun a b ↦ decide (a ≤ b))')


_PATH_BREATH = '''
abbrev PathNote := Duration × Duration × Nat × Nat × Duration

def pathInsertNote (n : PathNote) : List PathNote → List PathNote
  | [] => [n]
  | x :: xs =>
    if n.1 < x.1 ∨ (n.1 = x.1 ∧ (n.2.1 < x.2.1 ∨
        (n.2.1 = x.2.1 ∧ n.2.2.1 ≤ x.2.2.1))) then n :: x :: xs
    else x :: pathInsertNote n xs

def pathAirOK (start last : Duration) (instrument : Nat) : List PathNote → Bool
  | [] => true
  | (a, b, _, inst, limit) :: rest =>
    let reset := decide (instrument ≠ inst ∨ last < a)
    let onset := if reset then a else start
    decide (limit = 0 ∨ b ≤ onset + limit) &&
      pathAirOK onset (if reset then b else max last b) inst rest

def pathPlayerAirOK (parts : List (Voice × Nat × Nat × Duration)) : Bool :=
  let groups := parts.mapM fun (v, rank, inst, limit) ↦ do
    let notes ← pathNotes v 0 pathSections
    return notes.map fun (a, b) ↦ (a, b, rank, inst, limit)
  match groups with
  | none => true
  | some rows => pathAirOK 0 0 0 (rows.flatten.foldr pathInsertNote [])
'''


def _path_summary(lines, data, checks, expressions, test):
    lines.append(_PATH_BREATH)
    players = {}
    instruments = sorted({cfg['instrument'] for cfg in data['ensemble'].values()})
    for rank, part in enumerate(sorted(data['names'])):
        cfg = data['ensemble'][part]
        instrument = instruments.index(cfg['instrument']) + 1
        limit = cfg['model']['breath_seconds'] or 0
        players.setdefault(cfg['player'], []).append(f'({_voice(data, part)}, {rank}, {instrument}, {_dur(limit)})')
    boundary = 'certifiedScore.voices.all fun v ↦ (pathNotes v 0 pathSections).isSome'
    air = ' && '.join('pathPlayerAirOK [' + ', '.join(parts) + ']' for parts in players.values())
    test(lines, 'path_boundary', boundary, not any(r['kind']=='path_boundary' for r in checks))
    test(lines, 'path_breath', air, all(r['valid'] for r in checks if r['kind']=='path_breath'))
    expr = ' && '.join(f'({term})' for term in [boundary, air, *expressions])
    test(lines, 'path_playability', expr, all(r['valid'] for r in checks))


def _path_changes(lines, data, score, pairs, test, *, include_workloads, checks):
    from .ensemble import performance_times, workloads
    voices = {p: c._time_voice(v) for p, v in zip(data['names'], score['voices'], strict=True)}
    clock = performance_times(data, voices)
    sections = [section_span(data, section) for section in data['media']['path']]
    for name, items in [('pathClock', sorted(clock.items())), ('pathSections', sections)]:
        values = ',\n  '.join(f'({_dur(a)}, {_dur(b)})' for a, b in items)
        lines.append(f'def {name} : List (Duration × Duration) :=\n  [{values}]')
    lines.append(_PATH_CHANGES)

    active: dict[str, list[tuple]] = {p: [] for p in voices}
    crossing = set()
    offset = q(0)
    for start, stop in sections:
        for part, voice in voices.items():
            for a, b, event in voice:
                if event['pitch'] is None or b <= start or stop <= a:
                    continue
                if a < start or stop < b:
                    crossing.add(part)
                active[part].append((offset + clock[a] - clock[start], offset + clock[b] - clock[start]))
        offset += clock[stop] - clock[start]
    expressions = []
    for name, i, j, ms in pairs:
        x, y = data['names'][i], data['names'][j]
        gap = q(ms) / 1000
        valid = x not in crossing and y not in crossing and all(
            b + gap <= t or u + gap <= a for a, b in active[x] for t, u in active[y])
        expr = f'pathSwitchOK {_dur(gap)} {_voice(data, x)} {_voice(data, y)}'
        test(lines, 'path_' + name, expr, valid)
        expressions.append(expr)
    if include_workloads and data.get('workloads'):
        lines.append(_PATH_WORKLOAD)
        route = {p: [(a, b, True) for a, b in spans] for p, spans in active.items()}
        seconds = {t: t for spans in active.values() for span in spans for t in span}
        loads = workloads(data, route, seconds)
        for i, (player, cfg) in enumerate(data['workloads'].items()):
            parts = [p for p in voices if data['ensemble'][p]['player'] == player]
            refs = ', '.join(_voice(data, p) for p in parts)
            width, limit = (q(cfg[k]) / 1000 for k in ('window_ms', 'max_active_ms'))
            expr = f'pathWorkloadOK {_dur(width)} {_dur(limit)} [{refs}]'
            test(lines, f'path_workload_{i}', expr, crossing.isdisjoint(parts) and loads[player]['valid'])
            expressions.append(expr)
    if checks is not None:
        _path_summary(lines, data, checks, expressions, test)


_MEDIA = '''
def seamOK (finish start : Duration) (v : Voice) : Bool :=
  let es := timeline v
  (es.any fun e ↦ decide (e.stop = finish)) && (es.any fun e ↦ decide (e.start = start)) &&
  ((es.filter fun e ↦ decide (e.stop = finish)).map eventKey ==
   (es.filter fun e ↦ decide (e.start = start)).map eventKey)

def cueOK (t : Duration) (v : Voice) (frames target tolerance : Duration) : Bool :=
  (timeline v).any (fun e ↦ decide (e.start = t) && e.pitch.isSome) &&
  decide (frames ≤ target + tolerance ∧ target ≤ frames + tolerance)
'''


def _media_checks(data,report):
    cfg = data['media']
    tempo = [(q(0),data['bpm'])] + [(q(t),bpm) for t,bpm in data.get('performance',{}).get('tempi',[])]
    for i,cue in enumerate(cfg['cues']):
        t = q(cue['beat'])
        chunks = []
        for (start,bpm),(end,_) in zip(tempo,tempo[1:]+[(t,0)]):
            if start>=t:
                break
            chunks.append(f'{_dur(min(t,end)-start)} * {_dur(q(60)/bpm)}')
        frames = f'(({" + ".join(chunks) or "0"}) * {_dur(cfg["fps"])})'
        expr = (f'cueOK {_dur(t)} {_voice(data,cue["part"])} {frames} '
                f'{_dur(cue["frame"])} {_dur(cue["tolerance"])}')
        yield f'frame_{i}',expr,report['media']['cues'][i]['valid']
    for i,(left,right) in enumerate(cfg['edges']):
        finish,start = section_span(data,left)[1],section_span(data,right)[0]
        expr = f'certifiedScore.voices.all (seamOK {_dur(finish)} {_dur(start)})'
        yield f'transition_{i}',expr,report['media']['edges'][i]['valid']


def _part_checks(data, score, report):
    for i,entry in enumerate(data.get('layers',[])):
        a,b = section_span(data,entry['section'])
        lo,hi = entry['minimum'],entry['maximum']
        voices = ','.join(_voice(data,p) for p in data['names'])
        expr = f'layersOK {_dur(a)} {_dur(b)} {lo} {hi} [{voices}]'
        valid = all(lo<=len(w['active'])<=hi for w in report['windows'] if q(w['start'])<b and a<q(w['end']))
        yield f'layers_{i}',expr,valid
    if 'ensemble' in data:
        for i,part in enumerate(data['names']):
            lo,hi = data['ensemble'][part]['model']['range']
            keys = [midi(e) for e in score['voices'][i] if e['pitch'] is not None]
            expr = f'playerOK {lo} {hi} {_voice(data,part)}'
            yield f'player_{i}',expr,bool(keys) and all(lo<=k<=hi for k in keys)


_FIRST_SPECIES = '''
def speciesOK (x y : Voice) (limit lo hi : Nat) : Bool :=
  let a := timeline x
  let b := timeline y
  let pairs := (a.zip b).filterMap fun (s,t) ↦ do
    guard (s.start == t.start && s.stop == t.stop)
    return (← eventKey s, ← eventKey t)
  let edge := fun p : Int × Int ↦ [-12, 0, 7, 12].contains (p.1 - p.2)
  let perfect := fun p : Int × Int ↦ [0, 7, 12].contains (p.1 - p.2).natAbs
  let steps := pairs.zip (pairs.drop 1)
  let total := (steps.map fun (p,q) ↦ (p.1 - q.1).natAbs).sum
  decide (2 ≤ pairs.length ∧ pairs.length = a.length ∧ a.length = b.length) &&
    pairs.head?.any edge && pairs.getLast?.any edge &&
    decide ((pairs.filter perfect).length ≤ limit ∧ lo ≤ total ∧ total ≤ hi) &&
    steps.all fun (p,q) ↦ !perfect q || decide ((q.1 - p.1) * (q.2 - p.2) ≤ 0)
'''


def emit(lines, data, score, report, analysis, test, *, include_relative, include_path_changes,
         include_path_workloads, include_path_summary):
    structure = (data.get('phrases') or data.get('textures') or data.get('contours') or
                 any(g['hard'] for g in data['grammars']))
    ordinary = 'track' in data and not data['chorale']
    windows = data.get('window_proof')==1
    species = data.get('first_species')
    witnesses = any(row['status'] == 'feasible' for row in report.get('fingerings', {}).values())
    relative = list(relative_events(data)) if include_relative else []
    if not any((structure, data['shares'], ordinary, data.get('densities'), windows, species, relative,
                data.get('part_meters') and report.get('part_downbeats'), data.get('lyrics'),
                data.get('workloads'), witnesses, data.get('section_cadences'))):
        return []
    if 'import Syntax.RuleSet' not in lines:
        lines.insert(1, 'import Syntax.RuleSet')
    lines.append(_WINDOWS)
    scope = []
    for row in report.get('part_downbeats', []):
        voice = _voice(data, row['part'])
        tones = list(report['harmony'][row['slot']]['chord'])
        expr = (f'(timeline {voice}).any (fun e ↦ decide (e.start = {_dur(row["start"])}) && '
                f'(eventKey e).any (fun k ↦ ({tones} : List Int).contains (k % 12)))')
        test(lines, row['id'], expr, row['valid'])
        scope.append(row['id'])
    for name, expr, valid in _relative_checks(data, score, report, relative):
        test(lines, name, expr, valid)
        scope.append(name)
    if species:
        lines.append(_FIRST_SPECIES)
        lo,hi = species['motion']
        expr = (f'speciesOK {_voice(data,species["part"])} {_voice(data,species["cantus"])} '
                f'{species["max_perfect"]} {lo} {hi}')
        valid = all(x['valid'] for x in report['part_writing'] if x['kind'].startswith('species_'))
        test(lines,'first_species',expr,valid)
        scope.append('first_species')
    if 'media' in data:
        lines.append(_MEDIA)
        for name,expr,valid in _media_checks(data,report):
            test(lines,name,expr,valid)
            scope.append(name)
        if include_path_changes and data['media'].get('check_players'):
            pairs = list(_change_pairs(data))
            if include_path_summary or pairs or include_path_workloads and data.get('workloads'):
                _path_changes(lines, data, score, pairs, test, include_workloads=include_path_workloads,
                              checks=report['media']['players'] if include_path_summary else None)
                if include_path_summary:
                    scope.extend(['path_boundary', 'path_breath', 'path_playability'])
                scope.extend('path_' + name for name, *_ in pairs)
                if include_path_workloads:
                    scope.extend(f'path_workload_{i}' for i, _ in enumerate(data.get('workloads', {})))
    if 'workloads' in data:
        lines.append(_WORKLOAD)
        for name, expr, valid in _workload_checks(data, score, report):
            test(lines, name, expr, valid)
            scope.append(name)
    if witnesses:
        lines.insert(1, 'import Syntax.Instruments.Strings')
        lines.append(_FINGERING)
        for name, expr, valid in _fingering_checks(data, score, report):
            test(lines, name, expr, valid)
            scope.append(name)
    if windows:
        lines.append(_PART_CHECKS)
        if 'instrument_changes' in report:
            lines.append(_CHANGES)
            for name,expr,valid in _change_checks(data,score,report):
                test(lines,name,expr,valid)
                scope.append(name)
        for name,expr,valid in _part_checks(data,score,report):
            test(lines,name,expr,valid)
            scope.append(name)
    for part, entries in data.get('lyrics', {}).items():
        positions = ', '.join(_dur(entry['onset']) for entry in entries)
        expr = (f'([{positions}] : List Duration).all fun t ↦ '
                f'(timeline {_voice(data, part)}).any fun e ↦ decide (e.start = t) && e.pitch.isSome')
        valid = all(row['event'] is not None for row in report['lyrics'][part])
        name = f'lyric_onsets_{data["names"].index(part)}'
        test(lines, name, expr, valid)
        scope.append(name)
    for i,row in enumerate(report.get('densities', [])):
        w = _window(data, row['part'], row['section'])
        count = f'((onsets {w}).filterMap eventKey).length'
        expr = f'decide ({row["minimum"]} ≤ {count} ∧ {count} ≤ {row["maximum"]})'
        test(lines, f'density_{i}', expr, row['minimum'] <= row['attacks'] <= row['maximum'])
        scope.append(f'density:{i}')
    for i, row in enumerate(report['returns']):
        link = row['link']
        fields = set(link['fields'])
        flags = f'{_bool(fields & {"theme", "pitch"})} {_bool(fields & {"theme", "rhythm"})}'
        src = _window(data, link['part'], link['source'])
        dst = _window(data, link['target_part'], link['target'])
        lines.append(f'def original{i} := returnEvents {flags} ({link["transpose"]}) {src}')
        lines.append(f'def reprise{i} := returnEvents {flags} 0 {dst}')
        test(lines, f'return_{i}', f'!original{i}.isEmpty && original{i} == reprise{i}', row['valid'])
        scope.append(f'return:{i}')
    if structure:
        spans = []
        for span, row in zip(track(data), report['harmony'], strict=True):
            bass = row['analysis']['bass'] if 'track' in data else row['chord'][0]
            spans.append(f'⟨{_dur(span["start"])}, {_dur(span["end"])}, {row["chord"]}, '
                         f'{scale(span["key"])}, {bass}⟩')
        lines.append(f'def contexts : List ContextSpan := [{", ".join(spans)}]')
        pitched = 'certifiedScore.voices'
        if 'drum_parts' in data:
            pitched = '[' + ', '.join(_voice(data,p) for p in data['names'] if p not in data['drum_parts']) + ']'
        lines.append(_STRUCTURE.replace('certifiedScore.voices.all',pitched+'.all'))
        for name, expr, ok in _structure(data, score, report):
            test(lines, name, expr, ok)
            scope.append(name)
    if ordinary or data.get('section_cadences'):
        lines.insert(1, 'import Syntax.Harmony.PartWriting')
        voices = harmonic_voices(data)
        definitions = _HARMONY.replace('certifiedScore.voices.filterMap',voices+'.filterMap')
        if any(row['analysis'].get('borrowed') for row in report['harmony']):
            definitions = definitions.replace('    | .natural d _ => [8,10,12]',
                '    | .borrowed d _ => [8,10,12].map fun n ↦ pc (Harmony.scalePitch (Harmony.parallelKey a.key) (d.val + n))\n'
                '    | .natural d _ => [8,10,12]')
        lines.append(definitions)
        if 'pedal_bass' in data:
            lines.append(f'''
def pedalOK (v : Voice) (first : Harmony.Analysis) (last : List Int) : Bool :=
  match timeline v with
  | [e] => e.pitch.any fun p ↦
    decide (e.stop = expectedBeats) &&
    (first.kind.tones first.key).head?.any (fun root ↦ pc p == pc root) &&
    last.contains (pc p) && {voices}.all fun other ↦
      (timeline other).all fun note ↦ note.pitch.all fun k ↦ decide (p.chromatic ≤ k.chromatic)
  | _ => false
''')
        for i, row in enumerate(report['harmony']):
            lines.append(f'def analysis{i} : Harmony.Analysis := {analysis(row["analysis"])}')
    if data.get('suspensions'):
        lines.append(_SUSPENSION)
        for i, part in suspension_slots(data).items():
            row = data['track'][i]
            lines.append(f'def release{i} := suspensionRelease? analysis{i-1} analysis{i} '
                         f'{_dur(row["start"])} {_dur(row["end"])} {_voice(data, part)}')
    if ordinary and not data.get('lead_sheet'):
        for name, expr, ok in _harmony(data, score, report):
            test(lines, name, expr, ok)
            scope.append(name)
    return scope
