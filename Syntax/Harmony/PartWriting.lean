import Syntax.Harmony.Chromatic

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

structure Voicing where
  soprano : SpelledPitch
  alto : SpelledPitch
  tenor : SpelledPitch
  bass : SpelledPitch
  deriving DecidableEq, Repr

def Voicing.pitches (v : Voicing) := [v.soprano, v.alto, v.tenor, v.bass]

def Voicing.has (v : Voicing) (p : SpelledPitch) : Bool := v.pitches.any (sameSpelling p)

def Voicing.copies (v : Voicing) (p : SpelledPitch) : ℕ :=
  (v.pitches.filter (sameSpelling p)).length

structure Register where
  lowest : ℤ
  highest : ℤ
  deriving DecidableEq, Repr

def Register.admits (r : Register) (p : SpelledPitch) : Bool :=
  decide (r.lowest ≤ p.chromatic ∧ p.chromatic ≤ r.highest)

structure Practice where
  soprano : Register
  alto : Register
  tenor : Register
  bass : Register
  upperSpacing : ℤ
  lowerSpacing : ℤ
  maxLeap : ℕ
  allowOmittedFifth : Bool
  doubleRoot : Bool
  forbidDirect : Bool
  deriving DecidableEq, Repr

def chorale : Practice :=
  ⟨⟨60,79⟩, ⟨55,74⟩, ⟨48,67⟩, ⟨40,60⟩, 12, 19, 12, true, true, true⟩

def registers (r : Practice) (v : Voicing) : Bool :=
  r.soprano.admits v.soprano && r.alto.admits v.alto && r.tenor.admits v.tenor &&
  r.bass.admits v.bass

def ordered (v : Voicing) : Bool :=
  decide (v.bass.chromatic ≤ v.tenor.chromatic ∧ v.tenor.chromatic ≤ v.alto.chromatic ∧
    v.alto.chromatic ≤ v.soprano.chromatic)

def spaced (r : Practice) (v : Voicing) : Bool :=
  decide (v.soprano.chromatic - v.alto.chromatic ≤ r.upperSpacing ∧
    v.alto.chromatic - v.tenor.chromatic ≤ r.upperSpacing ∧
    v.tenor.chromatic - v.bass.chromatic ≤ r.lowerSpacing)

def essential (c : Chord) (v : Voicing) : Bool :=
  v.has c.root && v.has c.third && (c.seventh.isNone || c.seventh.any v.has)

def distributed (r : Practice) (a : Analysis) (c : Chord) (v : Voicing) : Bool :=
  if !v.has c.fifth then
    r.allowOmittedFifth && a.inversion == .root &&
      v.copies c.root == (if c.seventh.isSome then 2 else 3)
  else if c.seventh.isSome then true
  else if a.kind == .neapolitan then v.copies c.third == 2
  else if a.inversion == .second then v.copies c.fifth == 2
  else if a.inversion == .root && r.doubleRoot then
    v.copies c.root == 2 || (a.kind == .natural 5 .triad && v.copies c.third == 2)
  else true

def complete (r : Practice) (a : Analysis) (v : Voicing) : Bool :=
  match a.kind.tertian? a.key with
  | some c => essential c v && distributed r a c v
  | none => (a.kind.tones a.key).all v.has &&
      (a.kind != .augmented .italian || v.copies a.key.tonic == 2)

def noDoubledLeading (a : Analysis) (v : Voicing) : Bool :=
  decide (v.copies (offset a.key.tonic 6 11) ≤ 1) && match a.kind.target? a.key with
  | some t => decide (v.copies (offset t 6 11) ≤ 1)
  | none => true

def realization (r : Practice) (a : Analysis) (v : Voicing) : Bool :=
  a.valid && registers r v && ordered v && spaced r v &&
  (a.kind.bass? a.key a.inversion).any (sameSpelling v.bass) &&
  v.pitches.all (fun p ↦ (a.kind.tones a.key).any (sameSpelling p)) &&
  noDoubledLeading a v && complete r a v

theorem third_is_present {r : Practice} {a : Analysis} {v : Voicing} {c : Chord}
    (hc : a.kind.tertian? a.key = some c) (h : realization r a v = true) :
    ∃ p ∈ v.pitches, spelling c.third = spelling p := by
  have h₁ := (Bool.and_eq_true_iff.mp h).2
  simp only [complete, hc, essential, Bool.and_eq_true] at h₁
  simpa [Voicing.has, sameSpelling] using h₁.1.1.2

theorem highest_above_lowest {v : Voicing} (h : ordered v = true) :
    v.bass.chromatic ≤ v.soprano.chromatic := by
  simp only [ordered, decide_eq_true_eq] at h
  exact le_trans h.1 (le_trans h.2.1 h.2.2)

structure Motion where
  src : SpelledPitch
  dst : SpelledPitch
  deriving DecidableEq, Repr

def Motion.delta (m : Motion) := m.dst.chromatic - m.src.chromatic

def Motion.stepDown (m : Motion) : Bool :=
  decide (m.dst.diatonic = m.src.diatonic - 1 ∧ -2 ≤ m.delta ∧ m.delta ≤ -1)

def Motion.stepUp (m : Motion) : Bool :=
  decide (m.dst.diatonic = m.src.diatonic + 1 ∧ m.delta = 1)

def movements (v w : Voicing) : List Motion :=
  [⟨v.soprano,w.soprano⟩, ⟨v.alto,w.alto⟩, ⟨v.tenor,w.tenor⟩, ⟨v.bass,w.bass⟩]

def similar (u l : Motion) : Bool := decide (0 < u.delta * l.delta)

def perfect (u l : SpelledPitch) : Bool :=
  let n := (u.chromatic - l.chromatic) % 12
  n == 0 || n == 7

def parallelPerfect (u l : Motion) : Bool :=
  similar u l && perfect u.src l.src &&
    (u.src.chromatic - l.src.chromatic) % 12 == (u.dst.chromatic - l.dst.chromatic) % 12

def parallelFree (v w : Voicing) : Bool :=
  let s : Motion := ⟨v.soprano,w.soprano⟩
  let a : Motion := ⟨v.alto,w.alto⟩
  let t : Motion := ⟨v.tenor,w.tenor⟩
  let b : Motion := ⟨v.bass,w.bass⟩
  !parallelPerfect s a && !parallelPerfect s t && !parallelPerfect s b &&
  !parallelPerfect a t && !parallelPerfect a b && !parallelPerfect t b

def directOuter (v w : Voicing) : Bool :=
  let s : Motion := ⟨v.soprano,w.soprano⟩
  similar s ⟨v.bass,w.bass⟩ && perfect w.soprano w.bass && decide (2 < s.delta.natAbs)

def noOverlap (v w : Voicing) : Bool :=
  decide (v.soprano.chromatic ≥ w.alto.chromatic ∧ w.soprano.chromatic ≥ v.alto.chromatic ∧
    v.alto.chromatic ≥ w.tenor.chromatic ∧ w.alto.chromatic ≥ v.tenor.chromatic ∧
    v.tenor.chromatic ≥ w.bass.chromatic ∧ w.tenor.chromatic ≥ v.bass.chromatic)

def voiceLeading (r : Practice) (v w : Voicing) : Bool :=
  noOverlap v w && parallelFree v w && (!r.forbidDirect || !directOuter v w) &&
    (movements v w).all (fun m ↦ decide (m.delta.natAbs ≤ r.maxLeap))

theorem still_not_parallel (p q r : SpelledPitch) :
    parallelPerfect ⟨p,p⟩ ⟨q,r⟩ = false := by
  simp [parallelPerfect, similar, Motion.delta]

def leadingResolution (a b : Analysis) (m : Motion) : Bool :=
  match a.kind.target? a.key with
  | none => true
  | some t => !sameSpelling (offset t 6 11) m.src || (m.stepUp && sameSpelling t m.dst) ||
      (m.src == m.dst && (b.kind.target? b.key).any (sameSpelling t))

def seventhResolution (a b : Analysis) (m : Motion) : Bool :=
  match (a.kind.tertian? a.key).bind Chord.seventh with
  | none => true
  | some p => !sameSpelling p m.src || m.stepDown ||
      (m.src == m.dst && ((b.kind.tertian? b.key).bind Chord.seventh).any (sameSpelling p))

def alteredResolution (a : Analysis) (m : Motion) : Bool :=
  let p := offset a.key.tonic
  match a.kind with
  | .neapolitan =>
    (!sameSpelling (p 1 1) m.src || (m.stepDown && sameSpelling a.key.tonic m.dst) ||
      (m.delta == -2 && sameSpelling (p 6 11) m.dst)) &&
    (!sameSpelling (p 5 8) m.src || (m.stepDown && sameSpelling (p 4 7) m.dst))
  | .augmented _ =>
    (!sameSpelling (p 5 8) m.src || (m.stepDown && sameSpelling (p 4 7) m.dst)) &&
    (!sameSpelling (p 3 6) m.src || (m.stepUp && sameSpelling (p 4 7) m.dst))
  | _ => !a.sixFour ||
    ((!sameSpelling a.key.tonic m.src || (m.stepDown && sameSpelling (p 6 11) m.dst)) &&
     (!sameSpelling (scalePitch a.key 2) m.src || (m.stepDown && sameSpelling (p 1 2) m.dst)))

def tendencies (a b : Analysis) (v w : Voicing) : Bool :=
  (movements v w).all fun m ↦
    leadingResolution a b m && seventhResolution a b m && alteredResolution a m

def partWriting (r : Practice) (a b : Analysis) (v w : Voicing) : Bool :=
  connects a b && voiceLeading r v w && tendencies a b v w

theorem every_seventh_descends {a b : Analysis} {v w : Voicing} {p : SpelledPitch}
    (hs : (a.kind.tertian? a.key).bind Chord.seventh = some p)
    (h : tendencies a b v w = true) {m : Motion} (hm : m ∈ movements v w)
    (hp : sameSpelling p m.src = true) (hmove : m.src ≠ m.dst) :
    m.dst.diatonic = m.src.diatonic - 1 ∧ -2 ≤ m.delta ∧ m.delta ≤ -1 := by
  have h₁ := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true] at h₁
  simpa [seventhResolution, hs, hp, hmove, Motion.stepDown] using h₁.1.2

end Musiclib.Syntax.Harmony
