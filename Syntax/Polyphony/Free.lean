import Syntax.Polyphony.Ornaments

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Meter

def parallel : Option Dyad → Option Dyad → Bool
  | some a, some b =>
    let x := direction a.line.pitch b.line.pitch
    let y := direction a.other.pitch b.other.pitch
    [(0,0),(4,7)].contains a.interval && a.interval == b.interval && x != 0 && x == y
  | _, _ => false

def parallelTimes (fs : List Frame) (i j : ℕ) : List Duration :=
  let ds := project fs i j
  (ds.zip ds.tail).filterMap fun p ↦
    if parallel p.1 p.2 then p.2.map Dyad.time else none

abbrev PairValid (fs : List Frame) (i j : ℕ) :=
  parallelTimes fs i j = [] ∧ ∀ d ∈ inspectPair fs i j, d.resolution.isSome = true

abbrev Interacts (fs : List Frame) (i : ℕ) :=
  ∃ f ∈ fs, (f.part i).isSome = true ∧ 2 ≤ f.tones.length

abbrev Free (plan : Plan) (s : Score) :=
  plan.Fits s ∧ 2 ≤ s.voices.length ∧
    ∀ i ∈ List.range s.voices.length, Interacts (frames plan s) i ∧
      ∀ j ∈ List.range s.voices.length, i < j → PairValid (frames plan s) i j

theorem unresolved_excludes {plan : Plan} {s : Score} {i j : ℕ} (hij : i < j)
    (hj : j < s.voices.length) (d : Dissonance) (found : d ∈ inspectPair (frames plan s) i j)
    (bad : d.resolution = none) : ¬ Free plan s := by
  intro h
  have ok := ((h.2.2 i (List.mem_range.mpr (hij.trans hj))).2 j
    (List.mem_range.mpr hj) hij).2 d found
  rw [bad] at ok
  contradiction

structure Trio where
  bass : ℕ
  middle : ℕ
  high : ℕ
  deriving DecidableEq

structure Chord where
  bass : SpelledPitch
  middle : SpelledPitch
  high : SpelledPitch
  deriving DecidableEq

def Trio.chord (v : Trio) (f : Frame) : Option Chord := do
  let a ← f.part v.bass
  let b ← f.part v.middle
  let c ← f.part v.high
  return ⟨a.pitch, b.pitch, c.pitch⟩

private def widths : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((2,3),(4,7)), ((2,4),(4,7)), ((2,3),(5,8)), ((2,4),(5,9))]

def Chord.triad (c : Chord) : Bool :=
  let x := quality c.bass c.middle
  let y := quality c.bass c.high
  decide (c.bass.chromatic < c.middle.chromatic ∧ c.middle.chromatic < c.high.chromatic) &&
    (widths.contains (x,y) || widths.contains (y,x))

abbrev ContraryWithCommon (x y z : ℤ) :=
  (x = 0 ∨ y = 0 ∨ z = 0) ∧ (x < 0 ∨ y < 0 ∨ z < 0) ∧ (0 < x ∨ 0 < y ∨ 0 < z)

theorem unique_held {x y z : ℤ} (h : ContraryWithCommon x y z) :
    (x = 0 ∧ y ≠ 0 ∧ z ≠ 0) ∨ (y = 0 ∧ x ≠ 0 ∧ z ≠ 0) ∨ (z = 0 ∧ x ≠ 0 ∧ y ≠ 0) := by
  unfold ContraryWithCommon at h
  omega

def connects (a b : Chord) : Bool :=
  a.triad && b.triad && decide (ContraryWithCommon
    (b.bass.chromatic - a.bass.chromatic) (b.middle.chromatic - a.middle.chromatic)
    (b.high.chromatic - a.high.chromatic))

def Trio.connection (v : Trio) (fs : List Frame) (t u : Duration) : Bool :=
  let first := (fs.find? fun f ↦ f.time == t).bind v.chord
  let last := (fs.find? fun f ↦ f.time == u).bind v.chord
  match first, last with
  | some a, some b => decide (t < u) && connects a b
  | _, _ => false

abbrev Coordinated (plan : Plan) (s : Score) (v : Trio) (t u : Duration) :=
  Free plan s ∧ v.connection (frames plan s) t u = true

namespace Examples

def four : Plan := ⟨[full common]⟩
def upbeat : Plan := ⟨[pickup common 1, full common]⟩

private def c3 : SpelledPitch := ⟨.C,0,3⟩
private def e3 : SpelledPitch := ⟨.E,0,3⟩
private def g3 : SpelledPitch := ⟨.G,0,3⟩
private def c : SpelledPitch := ⟨.C,0,4⟩
private def d : SpelledPitch := ⟨.D,0,4⟩
private def e : SpelledPitch := ⟨.E,0,4⟩
private def f : SpelledPitch := ⟨.F,0,4⟩

private def weak (x y z : SpelledPitch) : Score :=
  ⟨[⟨[.note c3 4]⟩, ⟨[.note x 1, .note y 1, .note z 2]⟩]⟩

private def leanOn (z : SpelledPitch) : Score :=
  ⟨[⟨[.note c3 5]⟩, ⟨[.note ⟨.A,0,3⟩ 1, .note d 1, .note z 3]⟩]⟩

def suspension (held : Bool) : Score :=
  let prep : List Event := if held then [.note f 2] else [.note f 1, .note f 1]
  ⟨[⟨[.note ⟨.F,0,3⟩ 1, .note c3 4]⟩, ⟨prep ++ [.note e 3]⟩]⟩

private def early : Score :=
  ⟨[⟨[.note c3 2, .note g3 2]⟩, ⟨[.note e 1, .note d 3]⟩]⟩

private def readings (m : Plan) (s : Score) :=
  (inspectPair (frames m s) 0 1).map Dissonance.resolution

set_option maxRecDepth 4096 in
theorem ornaments : readings four (weak c d e) = [some (1,.passing)] ∧
    readings four (weak c d c) = [some (1,.neighbor)] ∧
    readings four (weak e f c) = [some (1,.escape)] ∧
    readings four early = [some (1,.anticipation)] ∧
    readings upbeat (leanOn c) = [some (1,.appoggiatura)] ∧
    readings upbeat (suspension true) = [some (1,.suspension)] ∧
    readings upbeat (suspension false) = [none] ∧ readings upbeat (leanOn e) = [none] ∧
    readings four (weak c d f) = [none,none] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def shift : Score :=
  ⟨[⟨[.note e3 2, .note c3 2]⟩, ⟨[.note g3 4]⟩, ⟨[.note c 2, .note e 2]⟩]⟩

def fifths : Score :=
  ⟨[⟨[.note c3 2, .note ⟨.D,0,3⟩ 2]⟩, ⟨[.note e3 2, .note ⟨.F,0,3⟩ 2]⟩,
    ⟨[.note g3 2, .note ⟨.A,0,3⟩ 2]⟩]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem ensemble : Free upbeat (suspension true) ∧ ¬ Free upbeat (suspension false) ∧
    Coordinated four shift ⟨0,1,2⟩ 0 2 ∧ ¬ Coordinated four shift ⟨0,2,1⟩ 0 2 ∧
    ¬ Free four ⟨shift.voices.drop 1⟩ ∧ parallelTimes (frames four fifths) 0 2 = [2] ∧
    ¬ Free four fifths := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Examples
end Musiclib.Syntax.Polyphony
