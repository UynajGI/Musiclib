import Math.Meter.Grid
import Syntax.RuleSet

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Meter

structure Tone where
  voice : ℕ
  index : ℕ
  pitch : SpelledPitch
  onset : Duration
  deriving DecidableEq

structure Frame where
  time : Duration
  strength : ℕ
  tones : List Tone
  deriving DecidableEq

def activeAt (t : Duration) (line : List TimedEvent × ℕ) : Option Tone := do
  let e ← line.1.find? fun e ↦ decide (e.start ≤ t ∧ t < e.stop)
  return ⟨line.2, e.index, ← e.pitch, e.start⟩

def frames (plan : Plan) (s : Score) : List Frame :=
  let lines := (s.voices.map timeline).zipIdx
  let ts := (lines.flatMap fun v ↦ v.1.flatMap fun e ↦ [e.start,e.stop]).eraseDups.mergeSort
  (ts.zip ts.tail).map fun ab ↦ ⟨ab.1, plan.strength ab.1, lines.filterMap (activeAt ab.1)⟩

def Frame.part (f : Frame) (i : ℕ) := f.tones.find? fun t ↦ t.voice == i

structure Dyad where
  time : Duration
  strength : ℕ
  line : Tone
  other : Tone
  upper : Bool
  deriving DecidableEq

def Frame.dyad (f : Frame) (i j : ℕ) : Option Dyad := do
  let a ← f.part i
  let b ← f.part j
  let upper := f.tones.any fun t ↦
    decide (t.pitch.chromatic < min a.pitch.chromatic b.pitch.chromatic)
  return ⟨f.time, f.strength, a, b, upper⟩

def Dyad.swap (d : Dyad) : Dyad := { d with line := d.other, other := d.line }

def quality (a b : SpelledPitch) : ℤ × ℤ :=
  let i := if a.chromatic ≤ b.chromatic then Interval.between a b else Interval.between b a
  (i.diatonic % 7, i.chromatic % 12)

def Dyad.interval (d : Dyad) := quality d.line.pitch d.other.pitch

def Dyad.stable (d : Dyad) : Bool :=
  [(0,0),(2,3),(2,4),(4,7),(5,8),(5,9)].contains d.interval ||
    (d.upper && d.interval == (3,5))

def direction (p q : SpelledPitch) := (q.chromatic - p.chromatic).sign

def step (p q : SpelledPitch) : Bool :=
  let i := Interval.between p q
  i.diatonic.natAbs == 1 && [1,2].contains i.chromatic.natAbs &&
    i.diatonic.sign == i.chromatic.sign

def leap (p q : SpelledPitch) : Bool :=
  let i := Interval.between p q
  decide (2 ≤ i.diatonic.natAbs ∧ 3 ≤ i.chromatic.natAbs) && i.diatonic.sign == i.chromatic.sign

inductive Ornament where
  | passing | neighbor | appoggiatura | suspension | anticipation | escape
  deriving DecidableEq, Repr

private def figure (l m r : Dyad) : Option Ornament := Id.run do
  let a := l.line.pitch
  let b := m.line.pitch
  let c := r.line.pitch
  let weak := decide (m.strength < l.strength ∧ m.strength < r.strength)
  let strong := decide (l.strength < m.strength ∧ r.strength < m.strength)
  let fixedLeft := l.other.pitch == m.other.pitch
  let fixedRight := m.other.pitch == r.other.pitch
  let linked := l.line.index == m.line.index && a == b && decide (m.line.onset < m.time)
  let resolves := r.line.onset == r.time
  let toward := direction a b
  let away := direction b c
  if strong && linked && !fixedLeft && fixedRight && resolves && step b c && away == -1 then
    return some .suspension
  if m.line.onset != m.time then return none
  if weak && fixedLeft && !fixedRight && a != b && b == c then return some .anticipation
  if !resolves || !fixedRight then return none
  if strong && leap a b && step b c && toward == -away then return some .appoggiatura
  if !weak || !fixedLeft || !step a b then return none
  if step b c && toward == away then return some .passing
  if step b c && a == c then return some .neighbor
  if leap b c && toward == -away then return some .escape
  return none

def classify (l m r : Dyad) : Option Ornament :=
  if l.stable = true ∧ m.stable = false ∧ r.stable = true then figure l m r else none

theorem endpoints_stable {l m r : Dyad} {k : Ornament} (h : classify l m r = some k) :
    l.stable = true ∧ m.stable = false ∧ r.stable = true := by
  unfold classify at h
  split at h
  next ok => exact ok
  next => contradiction

private def unchanged (a b : Option Dyad) : Bool :=
  match a, b with
  | some x, some y => x.line.index == y.line.index && x.other.index == y.other.index &&
      x.stable == y.stable
  | none, none => true
  | _, _ => false

private def compress (prev : Option Dyad) : List (Option Dyad) → List (Option Dyad)
  | [] => []
  | d :: ds => if unchanged prev d then compress prev ds else d :: compress d ds

def project (fs : List Frame) (i j : ℕ) : List (Option Dyad) :=
  compress none (fs.map fun f ↦ f.dyad i j)

def treatment (prev : Option Dyad) (d : Dyad) (next : Option Dyad) : Option (ℕ × Ornament) := do
  let l ← prev
  let r ← next
  if let some k := classify l d r then return (d.line.voice, k)
  return (d.other.voice, ← classify l.swap d.swap r.swap)

structure Dissonance where
  time : Duration
  first : ℕ × ℕ
  second : ℕ × ℕ
  resolution : Option (ℕ × Ornament)
  deriving DecidableEq

def inspectFrom (prev : Option Dyad) : List (Option Dyad) → List Dissonance
  | [] => []
  | none :: ds => inspectFrom none ds
  | some d :: ds =>
    let rest := inspectFrom (some d) ds
    if d.stable then rest else
      ⟨d.time, (d.line.voice,d.line.index), (d.other.voice,d.other.index),
        treatment prev d ds.head?.join⟩ :: rest

def inspectPair (fs : List Frame) (i j : ℕ) := inspectFrom none (project fs i j)

end Musiclib.Syntax.Polyphony
