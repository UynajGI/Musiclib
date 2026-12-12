import Core.Time

namespace Musiclib.Syntax.EastAsia.Sanjo
open Musiclib.Core

inductive Jangdan where
  | jinyang | jungmori | jungjungmori | gutgeori | jajinGutgeori | jajinmori
  deriving DecidableEq

def grouping : Jangdan → List ℕ
  | .jinyang => [6, 6, 6, 6]
  | .jungmori => [12]
  | .jungjungmori | .gutgeori | .jajinGutgeori | .jajinmori => [3, 3, 3, 3]

abbrev Cycle := List (List Duration)

def fits (j : Jangdan) (xs : Cycle) : Bool :=
  decide (xs.map List.length = grouping j ∧ ∀ d ∈ xs.flatten, 0 < d)

def beatTree (xs : Cycle) : BeatTree :=
  .group (xs.map fun beats ↦ .group (beats.map BeatTree.beat))

def phase (j : Jangdan) (index : ℕ) : ℕ := index % (grouping j).sum

theorem count_units (j : Jangdan) (xs : Cycle) (h : fits j xs = true) :
    xs.flatten.length = (grouping j).sum := by
  simp only [fits, decide_eq_true_eq] at h
  rw [← h.1]
  clear h
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatten_cons, List.length_append, List.map_cons,
      List.sum_cons, ih]

theorem same_phase (j : Jangdan) (xs : Cycle) (h : fits j xs = true) (i : ℕ) :
    phase j (i + xs.flatten.length) = phase j i := by
  rw [count_units j xs h]
  exact Nat.add_mod_right _ _

def fourTriples : Cycle := List.replicate 4 [1, 1, 1]

theorem rhythm_examples :
    fits .jungjungmori fourTriples = true ∧ fits .jajinmori fourTriples = true ∧
    fits .jungmori fourTriples = false ∧ fits .jungmori [List.replicate 12 1] = true ∧
    fits .jinyang (List.replicate 4 (List.replicate 6 1)) = true ∧
    fits .gutgeori (List.replicate 4 [1, 0, 2]) = false ∧
    (beatTree fourTriples).duration = 12 := by decide +kernel

inductive Part where
  | daseureum
  | measured (rhythm : Jangdan)
  | lateJajin
  | hwimori
  deriving DecidableEq

def seven : List Part :=
  [.daseureum, .measured .jinyang, .measured .jungmori, .measured .jungjungmori,
   .lateJajin, .measured .jajinmori, .hwimori]

def eight : List Part :=
  [.daseureum, .measured .jinyang, .measured .jungmori, .measured .jungjungmori,
   .measured .gutgeori, .measured .jajinGutgeori, .measured .jajinmori, .hwimori]

def expand : Part → List Part
  | .lateJajin => [.measured .gutgeori, .measured .jajinGutgeori]
  | p => [p]

def recognized (xs : List Part) : Bool := decide (xs = seven ∨ xs = eight)

theorem same_outline (xs : List Part) (h : recognized xs = true) : xs.flatMap expand = eight := by
  simp only [recognized, decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> rfl

def sectionAt (cut total n : ℕ) : Option Jangdan :=
  if 0 < cut ∧ cut < total ∧ 0 < n ∧ n ≤ total then
    if n ≤ cut then some .gutgeori else some .jajinGutgeori
  else none

theorem fast_section (cut total n : ℕ) :
    sectionAt cut total n = some .jajinGutgeori ↔ 0 < cut ∧ cut < n ∧ n ≤ total := by
  by_cases h : 0 < cut ∧ cut < total ∧ 0 < n ∧ n ≤ total
  · rw [sectionAt, ite_eq_left h]
    split
    · exact iff_of_false (by decide) (by omega)
    · exact iff_of_true rfl (by omega)
  · simp [sectionAt, h]
    omega

theorem choi_oksam_examples :
    recognized seven = true ∧ recognized eight = true ∧ recognized (seven.drop 1) = false ∧
    sectionAt 91 154 91 = some .gutgeori ∧ sectionAt 91 154 92 = some .jajinGutgeori ∧
    sectionAt 91 154 155 = none ∧ sectionAt 154 154 91 = none := by decide

end Musiclib.Syntax.EastAsia.Sanjo
