import Syntax.Instruments.Ensemble

namespace Musiclib.Syntax.Instruments.Strings
open Musiclib.Core

def distance (a b : ℕ) := (a - b) + (b - a)

abbrev Shift (travel : ℕ → Duration) (a b : Note) (x y : ℕ) :=
  (a.overlaps b → x = y) ∧
  (a.stop ≤ b.start → a.stop + travel (distance x y) ≤ b.start) ∧
  (b.stop ≤ a.start → b.stop + travel (distance y x) ≤ a.start)

theorem shift_obstruction {travel : ℕ → Duration} {a b : Note} {x y : ℕ}
    (ordered : a.stop ≤ b.start) (short : b.start < a.stop + travel (distance x y)) :
    ¬ Shift travel a b x y := fun h ↦ (not_le_of_gt short) (h.2.1 ordered)

abbrev Finger := Fin 4

abbrev Fingering (reach : Finger → Band) (finger : Option Finger) (position offset : ℕ) :=
  (offset = 0 ↔ finger = none) ∧
  ∀ i ∈ finger.toList, 0 < position ∧ (reach i).contains ((offset : ℤ) - position)

abbrev Separate (f g : Option Finger) := ∀ i ∈ f.toList, g ≠ some i

namespace Guitar

structure Setup (count : ℕ) where
  tuning : Fin count → ℤ
  frets : ℕ
  reach : Finger → Band
  travel : ℕ → Duration

structure Stop (count : ℕ) where
  string : Fin count
  fret : ℕ
  finger : Option Finger
  position : ℕ

variable {count : ℕ}

def Matches (p : Setup count) (n : Note) (a : Stop count) : Prop :=
  n.start < n.stop ∧ n.pitch.chromatic = p.tuning a.string + a.fret ∧ a.fret ≤ p.frets ∧
  Fingering p.reach a.finger a.position a.fret

def Together (p : Setup count) (a b : Note) (u v : Stop count) : Prop :=
  Shift p.travel a b u.position v.position ∧
    (a.overlaps b → u.string ≠ v.string ∧ Separate u.finger v.finger)

instance (p : Setup count) (n : Note) (u : Stop count) : Decidable (Matches p n u) := by
  unfold Matches
  infer_instance

instance (p : Setup count) (a b : Note) (u v : Stop count) : Decidable (Together p a b u v) := by
  unfold Together
  infer_instance

def Playable (p : Setup count) (s : Score) (plan : Note → Stop count) : Prop :=
  (∀ n ∈ notes s, Matches p n (plan n)) ∧
  (notes s).Pairwise (fun a b ↦ Together p a b (plan a) (plan b))

instance (p : Setup count) (s : Score) (plan : Note → Stop count) :
    Decidable (Playable p s plan) := by
  unfold Playable
  infer_instance

theorem fret_unique {p : Setup count} {n : Note} {u v : Stop count}
    (hu : Matches p n u) (hv : Matches p n v) (same : u.string = v.string) : u.fret = v.fret := by
  have h := hu.2.1.symm.trans hv.2.1
  rw [same] at h
  omega

theorem collision {p : Setup count} {a b : Note} {u v : Stop count}
    (overlap : a.overlaps b) (same : u.string = v.string) : ¬ Together p a b u v :=
  fun h ↦ (h.2 overlap).1 same

namespace Example

def standard : Setup 6 :=
  ⟨fun i ↦ match i.val with
    | 0 => 40 | 1 => 45 | 2 => 50 | 3 => 55 | 4 => 59 | _ => 64,
    19, fun i ↦ ⟨i.val, i.val⟩, fun d ↦ if d = 0 then 0 else 1⟩

def shiftScore (gap : List Event) : Score :=
  ⟨[⟨[.note ⟨.F, 0, 2⟩ 1] ++ gap ++ [.note ⟨.A, 0, 2⟩ 1]⟩]⟩

def move (n : Note) : Stop 6 :=
  if n.index = 0 then ⟨0, 1, some 0, 1⟩ else ⟨0, 5, some 0, 5⟩

theorem rest_enables_shift : Playable standard (shiftScore [.rest 1]) move ∧
    ¬ Playable standard (shiftScore []) move := by decide +kernel

def fourth : Score := ⟨[⟨[.note ⟨.A, 0, 2⟩ 1]⟩, ⟨[.note ⟨.D, 0, 3⟩ 1]⟩]⟩

def chord (d : Stop 6) (n : Note) : Stop 6 :=
  if n.voice = 0 then ⟨1, 0, none, 5⟩ else d

theorem open_strings : Playable standard fourth (chord ⟨2, 0, none, 5⟩) ∧
    ¬ Playable standard fourth (chord ⟨1, 5, some 0, 5⟩) := by decide +kernel

end Example
end Guitar

namespace Bowed

structure Setup (count : ℕ) where
  openCents : Fin count → ℤ
  reach : Finger → Band
  travel : ℕ → Duration
  maxOffset : ℕ
  tolerance : ℕ
  intervalTolerance : ℕ
  bowLength : ℕ
  minStroke : Note → ℕ
  maxStroke : Note → ℕ

structure Stroke where
  initial : ℕ
  final : ℕ
  deriving DecidableEq

structure Stop (count : ℕ) where
  string : Fin count
  offset : ℕ
  position : ℕ
  finger : Option Finger
  stroke : Stroke

variable {count : ℕ}

def cents (p : Setup count) (u : Stop count) : ℤ := p.openCents u.string + u.offset

abbrev Bowing (p : Setup count) (n : Note) (s : Stroke) :=
  s.initial ≤ p.bowLength ∧ s.final ≤ p.bowLength ∧ s.initial ≠ s.final ∧
  p.minStroke n ≤ distance s.initial s.final ∧ distance s.initial s.final ≤ p.maxStroke n

def Matches (p : Setup count) (n : Note) (u : Stop count) : Prop :=
  n.start < n.stop ∧ u.offset ≤ p.maxOffset ∧ Fingering p.reach u.finger u.position u.offset ∧
  within p.tolerance (cents p u) (100 * n.pitch.chromatic) ∧ Bowing p n u.stroke

abbrev DoubleStop (p : Setup count) (a b : Note) (u v : Stop count) :=
  distance u.string.val v.string.val = 1 ∧ a.start = b.start ∧ a.stop = b.stop ∧
  u.stroke = v.stroke ∧ Separate u.finger v.finger ∧
  within p.intervalTolerance (cents p v - cents p u)
    (100 * (b.pitch.chromatic - a.pitch.chromatic))

def Together (p : Setup count) (a b : Note) (u v : Stop count) : Prop :=
  Shift p.travel a b u.position v.position ∧ (a.overlaps b → DoubleStop p a b u v) ∧
    (a.stop = b.start → u.stroke.final = v.stroke.initial) ∧
    (b.stop = a.start → v.stroke.final = u.stroke.initial)

instance (p : Setup count) (n : Note) (u : Stop count) : Decidable (Matches p n u) := by
  unfold Matches
  infer_instance

instance (p : Setup count) (a b : Note) (u v : Stop count) : Decidable (Together p a b u v) := by
  unfold Together
  infer_instance

def Playable (p : Setup count) (s : Score) (plan : Note → Stop count) : Prop :=
  (∀ n ∈ notes s, Matches p n (plan n)) ∧
  (notes s).Pairwise (fun a b ↦ Together p a b (plan a) (plan b))

instance (p : Setup count) (s : Score) (plan : Note → Stop count) :
    Decidable (Playable p s plan) := by
  unfold Playable
  infer_instance

theorem interval_error {p : Setup count} {a b : Note} {u v : Stop count}
    (ha : Matches p a u) (hb : Matches p b v) :
    within (2 * p.tolerance) (cents p v - cents p u)
      (100 * (b.pitch.chromatic - a.pitch.chromatic)) := by
  have hu := ha.2.2.2.1
  have hv := hb.2.2.2.1
  unfold within at hu hv ⊢
  omega

theorem reversal {p : Setup count} {a b : Note} {u v : Stop count}
    (h : Together p a b u v) (hnext : Matches p b v) (touch : a.stop = b.start)
    (tip : u.stroke.final = p.bowLength) : v.stroke.final < v.stroke.initial := by
  have start := h.2.2.1 touch
  have stop := hnext.2.2.2.2.2.1
  have ne := hnext.2.2.2.2.2.2.1
  omega

namespace Example

def violin : Setup 4 :=
  ⟨fun i ↦ 5500 + 700 * (i.val : ℤ), fun _ ↦ ⟨-20, 500⟩,
    fun d ↦ if d = 0 then 0 else 1, 2400, 10, 4, 8, fun _ ↦ 1, fun _ ↦ 8⟩

def dyad : Score := ⟨[⟨[.note ⟨.G, 0, 3⟩ 1]⟩, ⟨[.note ⟨.E, 0, 4⟩ 1]⟩]⟩

def finger (offset : ℕ) (n : Note) : Stop 4 :=
  if n.voice = 0 then ⟨0, 0, 200, none, ⟨0, 8⟩⟩ else ⟨1, offset, 200, some 0, ⟨0, 8⟩⟩

theorem relative_tuning : Playable violin dyad (finger 200) ∧
    (∀ n ∈ notes dyad, Matches violin n (finger 205 n)) ∧
    ¬ Playable violin dyad (finger 205) := by decide +kernel

def repeated : Score := ⟨[⟨[.note ⟨.D, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 1]⟩]⟩

def bow (second : Stroke) (n : Note) : Stop 4 :=
  ⟨1, 0, 200, none, if n.index = 0 then ⟨0, 8⟩ else second⟩

theorem bow_change : Playable violin repeated (bow ⟨8, 0⟩) ∧
    ¬ Playable violin repeated (bow ⟨0, 8⟩) := by decide +kernel

end Example
end Bowed
end Musiclib.Syntax.Instruments.Strings
