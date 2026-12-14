import Syntax.Phrase.Lyrics
import Mathlib.Data.Finset.Max

namespace Musiclib.Syntax.Phrase.Lyrics
open Musiclib.Core Musiclib.Syntax.Instruments

structure Melisma where
  first : Note
  rest : List Note

def Melisma.last (x : Melisma) : Note := x.rest.getLast?.getD x.first

inductive Across where
  | firstFirst | lastLast | lastFirst

def Across.pair (x y : Melisma) : Across → Note × Note
  | .firstFirst => (x.first, y.first)
  | .lastLast => (x.last, y.last)
  | .lastFirst => (x.last, y.first)

def direction (a b : ℤ) : ℤ := if a < b then 1 else if b < a then -1 else 0

def agrees (x y : Melisma) (speechX speechY : ℤ) (mode : Across) : Bool :=
  let pair := mode.pair x y
  decide (direction pair.1.pitch.chromatic pair.2.pitch.chromatic = direction speechX speechY)

def SameDirection (a b c d : ℤ) := (a < b ∧ c < d) ∨ (a = b ∧ c = d) ∨ (a > b ∧ c > d)

theorem direction_eq_iff (a b c d : ℤ) :
    direction a b = direction c d ↔ SameDirection a b c d := by
  rcases lt_trichotomy a b with h | rfl | h <;>
    rcases lt_trichotomy c d with k | rfl | k <;>
    simp_all [direction, SameDirection, gt_iff_lt, ne_of_lt, ne_of_gt,
      not_lt_of_ge, le_of_lt]

theorem agrees_iff (x y : Melisma) (u v : ℤ) (mode : Across) :
    agrees x y u v mode = true ↔
      SameDirection (mode.pair x y).1.pitch.chromatic (mode.pair x y).2.pitch.chromatic u v := by
  simp only [agrees, decide_eq_true_eq, direction_eq_iff]

theorem one_note (a b : Note) (u v : ℤ) (mode : Across) :
    agrees ⟨a, []⟩ ⟨b, []⟩ u v mode = agrees ⟨a, []⟩ ⟨b, []⟩ u v .firstFirst := by
  cases mode <;> rfl

theorem distinct_observations :
    let x : Melisma := ⟨⟨0, 0, ⟨.C, 0, 4⟩, 0, 1⟩, [⟨0, 1, ⟨.E, 0, 4⟩, 1, 2⟩]⟩
    let y : Melisma := ⟨⟨0, 2, ⟨.D, 0, 4⟩, 2, 3⟩, [⟨0, 3, ⟨.E, 0, 4⟩, 3, 4⟩]⟩
    agrees x y 1 2 .firstFirst = true ∧ agrees x y 1 1 .lastLast = true ∧
      agrees x y 2 1 .lastFirst = true ∧ agrees x y 1 2 .lastFirst = false := by
  decide +kernel

variable {n m : ℕ} {f : Fin n → Fin m}

def fiber (f : Fin n → Fin m) (u : Fin m) := Finset.univ.filter fun i ↦ f i = u

theorem fiber_nonempty (hf : Underlay f) (u : Fin m) : (fiber f u).Nonempty := by
  obtain ⟨i, hi⟩ := hf.2 u
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

def onset (hf : Underlay f) (u : Fin m) := (fiber f u).min' (fiber_nonempty hf u)
def release (hf : Underlay f) (u : Fin m) := (fiber f u).max' (fiber_nonempty hf u)

theorem adjacent (hf : Underlay f) (u v : Fin m) (h : u.val + 1 = v.val) :
    (release hf u).val + 1 = (onset hf v).val := by
  have hu : f (release hf u) = u := (Finset.mem_filter.mp
    (Finset.max'_mem (fiber f u) (fiber_nonempty hf u))).2
  have hv : f (onset hf v) = v := (Finset.mem_filter.mp
    (Finset.min'_mem (fiber f v) (fiber_nonempty hf v))).2
  have lt : release hf u < onset hf v := by
    by_contra! he
    have rev := hf.1 he
    rw [hu, hv] at rev
    omega
  let i : Fin n := ⟨(release hf u).val + 1, by omega⟩
  have hl : release hf u < i := Nat.lt_succ_self _
  have hr : i ≤ onset hf v := lt
  have hlo := hf.1 hl.le
  have hhi := hf.1 hr
  rw [hu] at hlo
  rw [hv] at hhi
  have ei : f i = v := by
    by_contra e
    have hi : f i = u := by omega
    have le : i ≤ release hf u := Finset.le_max' (fiber f u) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    exact hl.not_ge le
  have hi : onset hf v ≤ i := Finset.min'_le (fiber f v) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ei⟩)
  exact congrArg Fin.val (le_antisymm hr hi)

def endpoints (hf : Underlay f) (tune : Fin n → Note) (u : Fin m) : Melisma :=
  ⟨tune (onset hf u), [tune (release hf u)]⟩

theorem adjacent_iff (hf : Underlay f) (tune : Fin n → Note) (speech : Fin m → ℤ)
    (u v : Fin m) (h : u.val + 1 = v.val) (mode : Across) :
    let i := match mode with
      | .firstFirst => onset hf u
      | _ => release hf u
    let j := match mode with
      | .lastLast => release hf v
      | _ => onset hf v
    (release hf u).val + 1 = (onset hf v).val ∧
    (agrees (endpoints hf tune u) (endpoints hf tune v) (speech u) (speech v) mode = true ↔
      SameDirection (tune i).pitch.chromatic (tune j).pitch.chromatic (speech u) (speech v)) := by
  refine ⟨adjacent hf u v h, ?_⟩
  rw [agrees_iff]
  cases mode <;> rfl

end Musiclib.Syntax.Phrase.Lyrics
