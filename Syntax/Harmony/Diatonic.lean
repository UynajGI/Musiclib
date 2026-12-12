import Syntax.TonalReduction

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

abbrev Degree := Fin 7

inductive Size where
  | triad | seventh
  deriving DecidableEq, Repr

inductive Inversion where
  | root | first | second | third
  deriving DecidableEq, Repr

def spelling (p : SpelledPitch) : Letter × ℤ := (p.letter, p.alter)

def sameSpelling (p q : SpelledPitch) : Bool := decide (spelling p = spelling q)

theorem sameSpelling_pitchClass {p q : SpelledPitch} (h : sameSpelling p q = true) :
    p.pitchClass = q.pitchClass := by
  simp [sameSpelling, spelling] at h
  simp [SpelledPitch.pitchClass, SpelledPitch.chromatic, h.1, h.2, show (12 : PitchClass12) = 0 by
    decide]

def stepOffset (m : Mode) (n : ℕ) : ℤ :=
  match n % 7 with
  | 0 => 0
  | 1 => 2
  | 2 => if m = .major then 4 else 3
  | 3 => 5
  | 4 => 7
  | 5 => if m = .major then 9 else 8
  | _ => if m = .major then 11 else 10

def scaleInterval (m : Mode) (n : ℕ) : Interval :=
  ⟨n, 12 * ((n / 7 : ℕ) : ℤ) + stepOffset m n⟩

def scalePitch (k : Key) (n : ℕ) : SpelledPitch := (scaleInterval k.mode n).applyTo k.tonic

theorem scaleStep_increasing (m : Mode) :
    ∀ i j : Degree, i < j → stepOffset m i.val < stepOffset m j.val := by
  cases m <;> decide +kernel

theorem scalePitch_octave (k : Key) (n : ℕ) :
    Interval.between (scalePitch k n) (scalePitch k (n + 7)) = ⟨7,12⟩ := by
  have hs : stepOffset k.mode (n + 7) = stepOffset k.mode n := by
    unfold stepOffset
    rw [Nat.add_mod_right]
  have h := Interval.between_trans k.tonic (scalePitch k n) (scalePitch k (n + 7))
  simp only [scalePitch, Interval.between_applyTo] at h ⊢
  generalize Interval.between ((scaleInterval k.mode n).applyTo k.tonic)
    ((scaleInterval k.mode (n + 7)).applyTo k.tonic) = t at h ⊢
  cases t
  simp only [scaleInterval, Interval.mk.injEq, hs] at h ⊢
  constructor <;> omega

structure Chord where
  root : SpelledPitch
  third : SpelledPitch
  fifth : SpelledPitch
  seventh : Option SpelledPitch
  deriving DecidableEq, Repr

def Chord.tones (c : Chord) : List SpelledPitch :=
  [c.root, c.third, c.fifth] ++ c.seventh.toList

def Chord.bass? (c : Chord) : Inversion → Option SpelledPitch
  | .root => some c.root
  | .first => some c.third
  | .second => some c.fifth
  | .third => c.seventh

def Chord.hasBass (c : Chord) (i : Inversion) (p : SpelledPitch) : Bool :=
  (c.bass? i).any (sameSpelling p)

def Chord.contains (c : Chord) (p : SpelledPitch) : Bool := c.tones.any (sameSpelling p)

def diatonic (k : Key) (d : Degree) (size : Size) : Chord :=
  let pitch := fun n ↦ scalePitch k (d.val + n)
  ⟨pitch 0, pitch 2, pitch 4, if size = .seventh then some (pitch 6) else none⟩

theorem diatonic_third (k : Key) (d : Degree) (size : Size) :
    ((diatonic k d size).third.diatonic - (diatonic k d size).root.diatonic) = 2 := by
  simp only [diatonic, scalePitch, Interval.applyTo, SpelledPitch.diatonic_ofCoordinates,
    scaleInterval]
  omega

theorem thirdInversion_iff_seventh (k : Key) (d : Degree) (size : Size) :
    ((diatonic k d size).bass? .third).isSome = true ↔ size = .seventh := by
  cases size <;> simp [diatonic, Chord.bass?]

def stackIntervals (m : Mode) (d : Degree) : ℤ × ℤ × ℤ :=
  let distance := fun n ↦ (scaleInterval m (d.val + n)).chromatic -
    (scaleInterval m d.val).chromatic
  (distance 2, distance 4, distance 6)

theorem stackIntervals_sound (k : Key) (d : Degree) :
    let c := diatonic k d .seventh
    (c.third.chromatic - c.root.chromatic, c.fifth.chromatic - c.root.chromatic,
     (scalePitch k (d.val + 6)).chromatic - c.root.chromatic) = stackIntervals k.mode d := by
  simp [diatonic, scalePitch, Interval.applyTo, stackIntervals]

theorem major_intervals : (List.finRange 7).map (stackIntervals .major) =
    [(4,7,11), (3,7,10), (3,7,10), (4,7,11), (4,7,10), (3,7,10), (3,6,10)] := by
  decide +kernel

theorem natural_minor_intervals : (List.finRange 7).map (stackIntervals .minor) =
    [(3,7,10), (3,6,10), (4,7,11), (3,7,10), (3,7,10), (4,7,11), (4,7,10)] := by
  decide +kernel

def inKey (k : Key) (p : SpelledPitch) : Bool :=
  (List.range 7).any fun n ↦ sameSpelling p (scalePitch k n)

def ordinaryRegion (m : Mode) (d : Degree) : Option Functional.Region :=
  match d.val with
  | 0 | 2 | 5 => some .tonic
  | 1 | 3 => some .predominant
  | _ => if m = .major then some .dominant else none

def regionalStep : Functional.Region → Functional.Region → Bool
  | .tonic, _ | .predominant, .predominant | .predominant, .dominant
  | .dominant, .dominant | .dominant, .tonic => true
  | _, _ => false

theorem predominant_before_tonic (f : Functional.Region)
    (h₁ : regionalStep .predominant f = true) (h₂ : regionalStep f .tonic = true) :
    f = .dominant := by
  cases f <;> simp_all [regionalStep]

end Musiclib.Syntax.Harmony
