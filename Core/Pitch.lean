import Mathlib.Data.ZMod.Basic

/-! # Pitch classes and written pitch -/

namespace Musiclib.Core

/-- A pitch class in an equal division with positive period `n`. -/
abbrev PitchClass (n : ℕ) [NeZero n] := ZMod n

/-- Default twelve-tone equal-temperament pitch class. -/
abbrev PitchClass12 := PitchClass 12

inductive Letter where
  | C | D | E | F | G | A | B
  deriving DecidableEq, Repr

/-- Diatonic step number measured upward from C. -/
def Letter.degree : Letter → ℤ
  | .C => 0 | .D => 1 | .E => 2 | .F => 3 | .G => 4 | .A => 5 | .B => 6

/-- Natural-note offsets in 12-EDO. -/
def Letter.semitones : Letter → ℤ
  | .C => 0 | .D => 2 | .E => 4 | .F => 5 | .G => 7 | .A => 9 | .B => 11

/-- Scientific pitch notation, with an integer alteration in semitones. -/
structure SpelledPitch where
  letter : Letter
  alter : ℤ
  octave : ℤ
  deriving DecidableEq, Repr

/-- Absolute chromatic coordinate with C in octave −1 at zero (MIDI numbering). -/
def SpelledPitch.chromatic (p : SpelledPitch) : ℤ :=
  12 * (p.octave + 1) + p.letter.semitones + p.alter

def SpelledPitch.pitchClass (p : SpelledPitch) : PitchClass 12 := (p.chromatic : ZMod 12)

/-- Signed diatonic steps and chromatic semitones preserve the written interval. -/
structure Interval where
  diatonic : ℤ
  chromatic : ℤ
  deriving DecidableEq, Repr

def Interval.between (p q : SpelledPitch) : Interval :=
  ⟨7 * (q.octave - p.octave) + q.letter.degree - p.letter.degree, q.chromatic - p.chromatic⟩

theorem Interval.between_trans (p q r : SpelledPitch) :
    between p r = ⟨(between p q).diatonic + (between q r).diatonic,
                   (between p q).chromatic + (between q r).chromatic⟩ := by
  unfold between
  congr 1 <;> dsimp <;> omega

/-- C♯4 and D♭4 have distinct spellings and the same 12-EDO pitch class. -/
theorem enharmonic_cs4_db4 :
    (⟨.C, 1, 4⟩ : SpelledPitch) ≠ ⟨.D, -1, 4⟩ ∧
    SpelledPitch.pitchClass ⟨.C, 1, 4⟩ = SpelledPitch.pitchClass ⟨.D, -1, 4⟩ := by decide

@[simp] theorem cs4_pitchClass : SpelledPitch.pitchClass ⟨.C, 1, 4⟩ = 1 := by decide

@[simp] theorem db4_pitchClass : SpelledPitch.pitchClass ⟨.D, -1, 4⟩ = 1 := by decide

/-- The letter at a diatonic index, with C as index zero. -/
def Letter.ofIndex (i : Fin 7) : Letter :=
  [Letter.C, .D, .E, .F, .G, .A, .B][i.val]'(by simpa using i.isLt)

theorem Letter.degree_ofIndex : ∀ i : Fin 7, (ofIndex i).degree = i.val := by decide

/-- Signed diatonic coordinate with C0 at the origin. -/
def SpelledPitch.diatonic (p : SpelledPitch) : ℤ := 7 * p.octave + p.letter.degree

/-- Realize both coordinates, retaining the prescribed letter even for large accidentals. -/
def SpelledPitch.ofCoordinates (d c : ℤ) : SpelledPitch :=
  let letter := Letter.ofIndex ⟨(d % 7).toNat, by omega⟩
  ⟨letter, c - (12 * (d / 7 + 1) + letter.semitones), d / 7⟩

@[simp] theorem SpelledPitch.diatonic_ofCoordinates (d c : ℤ) :
    (ofCoordinates d c).diatonic = d := by
  simp only [diatonic, ofCoordinates, Letter.degree_ofIndex]
  omega

@[simp] theorem SpelledPitch.chromatic_ofCoordinates (d c : ℤ) :
    (ofCoordinates d c).chromatic = c := by simp [chromatic, ofCoordinates]

/-- Transpose by a written interval (signed letter steps and semitones). -/
def Interval.applyTo (i : Interval) (p : SpelledPitch) : SpelledPitch :=
  .ofCoordinates (p.diatonic + i.diatonic) (p.chromatic + i.chromatic)

@[simp] theorem Interval.between_applyTo (i : Interval) (p : SpelledPitch) :
    between p (i.applyTo p) = i := by
  have hd := SpelledPitch.diatonic_ofCoordinates (p.diatonic + i.diatonic)
    (p.chromatic + i.chromatic)
  change (i.applyTo p).diatonic = p.diatonic + i.diatonic at hd
  unfold SpelledPitch.diatonic at hd
  cases i with
  | mk d c =>
    unfold between
    congr 1
    · dsimp only at hd ⊢
      omega
    · simp [applyTo]

@[simp] theorem Interval.pitchClass_applyTo (i : Interval) (p : SpelledPitch) :
    (i.applyTo p).pitchClass = p.pitchClass + (i.chromatic : PitchClass12) := by
  simp [applyTo, SpelledPitch.pitchClass]

end Musiclib.Core
