import Syntax.Harmony.Realizations
import Math.Observation

namespace Musiclib.Syntax.Harmony.Labels
open Musiclib.Core Musiclib.Math.Observation

abbrev Entry := Analysis × Voicing

def roman (x : Entry) := x.1.kind
def function (x : Entry) := x.1.kind.region x.1.key
def root (x : Entry) := (x.1.kind.tertian? x.1.key).map (fun c ↦ spelling c.root)
def played (x : Entry) := spelling x.2.bass
def figured (x : Entry) := (roman x, x.1.inversion)

def legal (r : Practice) (k : Key) (x : Entry) :=
  decide (x.1.key = k) && realization r x.1 x.2

variable {A B C : Type}

def agrees [DecidableEq B] [DecidableEq C] (xs : List A) (q : A → B) (p : A → C) :=
  xs.all fun x ↦ xs.all fun y ↦ decide (q x = q y → p x = p y)

def restrict (xs : List A) (q : A → B) (x : {x // x ∈ xs}) := q x.val

theorem agrees_iff [DecidableEq B] [DecidableEq C] (xs : List A) (q : A → B) (p : A → C) :
    agrees xs q p = true ↔ ∃! f, Factors (restrict xs q) (restrict xs p) f := by
  rw [unique_factor_iff]
  simp only [agrees, List.all_eq_true, decide_eq_true_eq, restrict, Subtype.forall]

theorem label_readings {r : Practice} {k : Key} {xs : List Entry}
    (h : xs.all (legal r k) = true) :
    agrees xs roman function = true ∧ agrees xs roman root = true ∧
    agrees xs figured played = true := by
  have info (x : Entry) (hx : x ∈ xs) : x.1.key = k ∧
      ((roman x).bass? k x.1.inversion).map spelling = some (played x) := by
    have ok := List.all_eq_true.mp h x hx
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq, realization] at ok
    have bass := ok.2.1.1.1.2
    refine ⟨ok.1, ?_⟩
    rw [ok.1] at bass
    unfold roman played
    cases e : x.1.kind.bass? k x.1.inversion with
    | none => simp [e] at bass
    | some p =>
      simp [e, sameSpelling] at bass
      exact congrArg some bass.symm
  simp only [agrees, List.all_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy eq
    simp only [function, (info x hx).1, (info y hy).1, show x.1.kind = y.1.kind from eq]
  · intro x hx y hy eq
    simp only [root, (info x hx).1, (info y hy).1, show x.1.kind = y.1.kind from eq]
  · intro x hx y hy eq
    have e := (info x hx).2
    rw [show roman x = roman y from congrArg Prod.fst eq,
      show x.1.inversion = y.1.inversion from congrArg Prod.snd eq, (info y hy).2] at e
    exact Option.some.inj e.symm

open Harmony.Examples in
theorem collisions :
    let i : Entry := (tonic, ⟨⟨.C,0,5⟩, ⟨.G,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,3⟩⟩)
    let i₆ : Entry := ({ tonic with inversion := .first },
      ⟨⟨.C,0,5⟩, ⟨.G,0,4⟩, ⟨.C,0,4⟩, ⟨.E,0,3⟩⟩)
    let vi : Entry := (⟨cMajor, .natural 5 .triad, .first⟩,
      ⟨⟨.A,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,4⟩, ⟨.C,0,3⟩⟩)
    let iv : Entry := (⟨cMajor, .natural 3 .triad, .second⟩,
      ⟨⟨.F,0,4⟩, ⟨.C,0,4⟩, ⟨.A,0,3⟩, ⟨.C,0,3⟩⟩)
    [i, i₆, vi, iv].all (legal chorale cMajor) = true ∧
    agrees [i, i₆] roman played = false ∧ agrees [i, i₆] root played = false ∧
    agrees [i, vi] function roman = false ∧ agrees [i, vi] played root = false ∧
    agrees [i, iv] played function = false ∧ agrees [i, i₆, vi, iv] figured played = true := by
  decide +kernel

private def octave (n : ℤ) (p : SpelledPitch) := { p with octave := p.octave + n }

private theorem move_octave (i : Interval) (n : ℤ) (p : SpelledPitch) :
    i.applyTo (octave n p) = octave n (i.applyTo p) := by
  have d (x : SpelledPitch) : (octave n x).diatonic = x.diatonic + 7 * n := by
    simp only [octave, SpelledPitch.diatonic]
    omega
  have c (x : SpelledPitch) : (octave n x).chromatic = x.chromatic + 12 * n := by
    simp only [octave, SpelledPitch.chromatic]
    omega
  apply SpelledPitch.ext_coordinates
  · simp only [d, Interval.applyTo, SpelledPitch.diatonic_ofCoordinates]
    omega
  · simp only [c, Interval.applyTo, SpelledPitch.chromatic_ofCoordinates]
    omega

private theorem preserve (i : Interval) {p q : SpelledPitch} (h : spelling p = spelling q) :
    spelling (i.applyTo p) = spelling (i.applyTo q) := by
  have e : p = octave (p.octave - q.octave) q := by
    obtain ⟨l, a, m⟩ := p
    obtain ⟨l', a', n⟩ := q
    simp [spelling] at h
    simp [octave, h.1, h.2]
  conv => lhs; rw [e, move_octave]
  rfl

theorem spelling_shift (i : Interval) (p q : SpelledPitch) :
    spelling (i.applyTo p) = spelling (i.applyTo q) ↔ spelling p = spelling q := by
  refine ⟨fun h ↦ ?_, preserve i⟩
  simpa using preserve ⟨-i.diatonic, -i.chromatic⟩ h

def line (i : Interval) (b : BassLine) : BassLine :=
  { b with key := ⟨i.applyTo b.key.tonic, b.key.mode⟩ }

def shift (i : Interval) (v : Voicing) : Voicing :=
  ⟨i.applyTo v.soprano, i.applyTo v.alto, i.applyTo v.tenor, i.applyTo v.bass⟩

private theorem commute (i j : Interval) (p : SpelledPitch) :
    j.applyTo (i.applyTo p) = i.applyTo (j.applyTo p) := by
  rw [Interval.applyTo_comp, Interval.applyTo_comp, add_comm i.diatonic, add_comm i.chromatic]

theorem bass_shift (i : Interval) (b : BassLine) : (line i b).bass = i.applyTo b.bass := by
  simp only [line, BassLine.bass, offset, scalePitch]
  rw [commute i (scaleInterval _ _), commute i ⟨0, _⟩]

theorem above_shift (i : Interval) (b : BassLine) (f : Figure) :
    (line i b).above f = i.applyTo (b.above f) := by
  simp only [line, BassLine.above, offset, scalePitch]
  rw [commute i (scaleInterval _ _), commute i ⟨0, _⟩]

theorem figures_shift (i : Interval) (b : BassLine) (v : Voicing) :
    satisfiesFigures (line i b) (shift i v) = true ↔ satisfiesFigures b v = true := by
  rw [Figured.existing_iff, Figured.existing_iff]
  simp [Figured.Covered, bass_shift, above_shift, Voicing.upper, shift, spelling_shift,
    show (line i b).intervals = b.intervals from rfl]

end Musiclib.Syntax.Harmony.Labels
