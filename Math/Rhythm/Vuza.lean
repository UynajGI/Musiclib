import Mathlib.GroupTheory.Complement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-! # Exact cyclic tilings and aperiodic Vuza canons -/

namespace Musiclib.Math.Rhythm.Vuza

variable {n : ℕ}

/-- Each time slot `x` has exactly one entry/onset pair whose sum is `x`. -/
def Tiling (A B : Finset (ZMod n)) : Prop :=
  Function.Bijective fun p : A × B => p.1.val + p.2.val

theorem tiling_iff_unique (A B : Finset (ZMod n)) : Tiling A B ↔
    ∀ x : ZMod n, ∃! p : A × B, p.1.val + p.2.val = x := Function.bijective_iff_existsUnique _

theorem card_mul [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B) : A.card*B.card = n := by
  simpa using Fintype.card_congr (Equiv.ofBijective _ h)

/-- Translation symmetries of the set, including the zero translation. -/
def periods (A : Finset (ZMod n)) : AddSubgroup (ZMod n) where
  carrier := {t | ∀ x, x+t ∈ A ↔ x ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]; exact (hb _).trans (ha _)
  neg_mem' := by
    intro a ha x
    simpa using (ha (x + -a)).symm

def Aperiodic (A : Finset (ZMod n)) := ∀ t ∈ periods A, t = 0

theorem aperiodic_iff (A : Finset (ZMod n)) : Aperiodic A ↔ periods A = ⊥ := by
  rw [eq_bot_iff]; rfl

/-- Requiring both factors to contain at least two elements excludes the order-one degeneracy. -/
def IsVuza (A B : Finset (ZMod n)) :=
  1 < A.card ∧ 1 < B.card ∧ Tiling A B ∧ Aperiodic A ∧ Aperiodic B

def entry72 : Finset (ZMod 72) := {0, 8, 16, 18, 26, 34}
def voice72 : Finset (ZMod 72) := {0, 1, 21, 24, 25, 30, 36, 45, 49, 60, 66, 69}

set_option maxRecDepth 12000 in
/-- Concrete 6-by-12 canon. All 72 sums are distinct and exhaust the cycle;
neither the entry pattern nor its translating voices have a nonzero period. -/
theorem canon72 : IsVuza entry72 voice72 := by
  unfold IsVuza Tiling Function.Bijective Function.Injective Function.Surjective Aperiodic
  change _ ∧ _ ∧ (_ ∧ _) ∧ (∀ t : ZMod 72, (∀ x, x+t ∈ entry72 ↔ x ∈ entry72) → t=0) ∧
    (∀ t : ZMod 72, (∀ x, x+t ∈ voice72 ↔ x ∈ voice72) → t=0)
  decide +kernel

end Musiclib.Math.Rhythm.Vuza
