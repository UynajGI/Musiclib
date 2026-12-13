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

theorem SpelledPitch.ext_coordinates {p q : SpelledPitch}
    (hd : p.diatonic = q.diatonic) (hc : p.chromatic = q.chromatic) : p = q := by
  obtain ⟨l, a, x⟩ := p
  obtain ⟨m, b, y⟩ := q
  have bound (s : Letter) : 0 ≤ s.degree ∧ s.degree < 7 := by cases s <;> decide
  have := bound l
  have := bound m
  change 7 * x + l.degree = 7 * y + m.degree at hd
  have h : l.degree = m.degree := by omega
  have eq : l = m := by
    cases l <;> cases m <;> first | rfl | exact absurd h (by decide)
  subst m
  change 12 * (x + 1) + l.semitones + a = 12 * (y + 1) + l.semitones + b at hc
  congr 1 <;> omega

@[simp] theorem SpelledPitch.ofCoordinates_self (p : SpelledPitch) :
    ofCoordinates p.diatonic p.chromatic = p := ext_coordinates (by simp) (by simp)

def SpelledPitch.coordinates : SpelledPitch ≃ ℤ × ℤ where
  toFun p := (p.diatonic, p.chromatic)
  invFun x := ofCoordinates x.1 x.2
  left_inv := ofCoordinates_self
  right_inv _ := Prod.ext (diatonic_ofCoordinates _ _) (chromatic_ofCoordinates _ _)

@[simp] theorem Interval.applyTo_between (p q : SpelledPitch) : (between p q).applyTo p = q := by
  apply SpelledPitch.ext_coordinates
  · rw [applyTo, SpelledPitch.diatonic_ofCoordinates]
    change (7 * p.octave + p.letter.degree) +
      (7 * (q.octave - p.octave) + q.letter.degree - p.letter.degree) =
      7 * q.octave + q.letter.degree
    omega
  · rw [applyTo, SpelledPitch.chromatic_ofCoordinates]
    change p.chromatic + (q.chromatic - p.chromatic) = q.chromatic
    omega

theorem Interval.unique_between (p q : SpelledPitch) : ∃! i : Interval, i.applyTo p = q := by
  refine ⟨between p q, applyTo_between _ _, ?_⟩
  rintro i rfl
  exact (between_applyTo _ _).symm

theorem Interval.applyTo_comp (i j : Interval) (p : SpelledPitch) :
    j.applyTo (i.applyTo p) =
      applyTo ⟨i.diatonic + j.diatonic, i.chromatic + j.chromatic⟩ p := by
  simp [applyTo, add_assoc]

@[simp] theorem Interval.undo (i : Interval) (p : SpelledPitch) :
    applyTo ⟨-i.diatonic, -i.chromatic⟩ (i.applyTo p) = p := by
  rw [applyTo_comp]
  simp [applyTo]

theorem Interval.same_key (p q : SpelledPitch) :
    p.chromatic = q.chromatic ↔ (between p q).chromatic = 0 := by
  change _ ↔ q.chromatic - p.chromatic = 0
  omega

theorem Interval.same_class (p q : SpelledPitch) :
    p.pitchClass = q.pitchClass ↔ (12 : ℤ) ∣ (between p q).chromatic := by
  rw [SpelledPitch.pitchClass, SpelledPitch.pitchClass, ZMod.intCast_eq_intCast_iff']
  change _ ↔ (12 : ℤ) ∣ q.chromatic - p.chromatic
  omega

theorem Interval.written_examples :
    between ⟨.C, 0, 4⟩ ⟨.C, 1, 4⟩ = ⟨0, 1⟩ ∧ between ⟨.C, 0, 4⟩ ⟨.D, -1, 4⟩ = ⟨1, 1⟩ ∧
    applyTo ⟨-7, -12⟩ ⟨.B, 2, 0⟩ = ⟨.B, 2, -1⟩ ∧
    between ⟨.D, -2, -3⟩ ⟨.D, 2, -3⟩ = ⟨0, 4⟩ := by decide +kernel

end Musiclib.Core
