import Math.Global.Chinese

namespace Musiclib.Syntax.EastAsia.Melody
open Musiclib.Core Musiclib.Global.Chinese

abbrev PC := PitchClass12

def relativeLine (gong : PC) (xs : List PC) : List PC := xs.map fun p ↦ p - gong

def cadence (m : Mode 5) (xs : List PC) : Bool :=
  let ys := relativeLine m.1 xs
  decide (ys.getLast? = some (pentatonic m.2) ∧ ∀ p ∈ ys, p ∈ List.ofFn pentatonic)

def stepCount : List PC → ℕ
  | [] | [_] => 0
  | p :: q :: rest =>
    (if q - p ∈ [2, 3, 9, 10] then 1 else 0) + stepCount (q :: rest)

def stepwiseZhi (gong : PC) (xs : List PC) : Bool :=
  cadence (gong, 3) xs && decide (xs.length ≤ 2 * stepCount (relativeLine gong xs))

theorem relative_shift (gong t : PC) (xs : List PC) :
    relativeLine (t + gong) (xs.map fun p ↦ t + p) = relativeLine gong xs := by
  simp [relativeLine, List.map_map, Function.comp_def]

theorem cadence_rotate (m : Mode 5) (t : PC) (xs : List PC) :
    cadence (rotate t m) (xs.map fun p ↦ t + p) = cadence m xs := by
  simp only [cadence, rotate, relative_shift]

theorem stepwise_shift (gong t : PC) (xs : List PC) :
    stepwiseZhi (t + gong) (xs.map fun p ↦ t + p) = stepwiseZhi gong xs := by
  simp only [stepwiseZhi, cadence, relative_shift, List.length_map]

theorem zhi_examples :
    stepwiseZhi 2 [6, 9, 11, 2, 11, 9] = true ∧
    stepwiseZhi 2 [6, 9, 11, 2, 11] = false ∧
    stepwiseZhi 2 [6, 7, 9, 11, 9] = false ∧
    cadence (2, 3) [2, 9, 2, 9] = true ∧ stepwiseZhi 2 [2, 9, 2, 9] = false := by
  decide +kernel

abbrev Tone := ℤ × ℕ

structure Cell where
  lead : List Tone
  anchor : Tone
  tail : List Tone

def notes (c : Cell) : List Tone := c.lead ++ c.anchor :: c.tail

def ticks (xs : List Tone) : ℕ := (xs.map Prod.snd).sum

def reduce (c : Cell) : Tone := (c.anchor.1, ticks (notes c))

def upperGrace (note : Tone) (d : ℕ) : Cell :=
  ⟨[(note.1 + 2, d)], (note.1, note.2 - d), []⟩

def audible (xs : List Tone) : Bool := decide (∀ x ∈ xs, 0 < x.2)

theorem upperGrace_exact (note : Tone) (d : ℕ) :
    audible (notes (upperGrace note d)) = true ↔ 0 < d ∧ d < note.2 := by
  simp [audible, notes, upperGrace]

theorem reduce_grace (note : Tone) (d : ℕ) (h : d < note.2) :
    reduce (upperGrace note d) = note := by
  simp [reduce, upperGrace, ticks, notes, Nat.add_sub_of_le h.le]

def anchors (xs : List Cell) : List (Tone × ℕ) :=
  xs.map fun c ↦ (reduce c, ticks c.lead)

def heterophony (xs ys : List Cell) : Bool :=
  audible (xs.flatMap notes) && audible (ys.flatMap notes) &&
    decide (anchors xs = anchors ys ∧ xs.flatMap notes ≠ ys.flatMap notes)

theorem total_ticks (xs : List Cell) :
    ticks (xs.flatMap notes) = ((anchors xs).map fun a ↦ a.1.2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have add (a b : List Tone) : ticks (a ++ b) = ticks a + ticks b := by simp [ticks]
    rw [List.flatMap_cons, add, ih]
    simp only [anchors, List.map_cons, List.sum_cons, reduce]

theorem synchronized (xs ys : List Cell) (h : heterophony xs ys = true) :
    ticks (xs.flatMap notes) = ticks (ys.flatMap notes) := by
  simp only [heterophony, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [total_ticks, total_ticks, h.2.1]

def plain : List Cell := [⟨[], (60, 4), []⟩, ⟨[], (64, 4), []⟩]
def filled : List Cell := [⟨[], (60, 2), [(62, 1), (60, 1)]⟩, ⟨[], (64, 4), []⟩]

theorem ornament_examples :
    audible (notes (upperGrace (64, 4) 1)) = true ∧
    audible (notes (upperGrace (64, 4) 4)) = false ∧
    heterophony plain filled = true ∧ heterophony plain plain = false ∧
    heterophony plain [upperGrace (60, 4) 1, ⟨[], (64, 4), []⟩] = false ∧
    heterophony plain [⟨[], (60, 3), []⟩, ⟨[], (64, 5), []⟩] = false := by decide

end Musiclib.Syntax.EastAsia.Melody
