import Core.Pitch

namespace Musiclib.Expectation.Narmour
open Musiclib.Core

structure Profile where
  registralDirection : Option Bool
  intervallicDifference : Option Bool
  registralReturn : ℕ
  proximity : ℕ
  closure : ℕ
  deriving DecidableEq, Repr

def direction (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

def tolerance (x y : ℤ) : ℕ := if direction x = direction y then 3 else 2

def similar (x y : ℤ) : Bool :=
  decide (x.natAbs ≤ y.natAbs + tolerance x y ∧ y.natAbs ≤ x.natAbs + tolerance x y)

def shrinks (x y : ℤ) : Bool := decide (y.natAbs + tolerance x y < x.natAbs)

def prediction (size : ℕ) (small large : Bool) : Option Bool :=
  if size ≤ 5 then some small else if 7 ≤ size then some large else none

def profile (x y : ℤ) : Profile :=
  let same := decide (direction x = direction y)
  let reverses := (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x)
  { registralDirection := prediction x.natAbs same (!same)
    intervallicDifference := prediction x.natAbs (similar x y) (shrinks x y)
    registralReturn := if reverses then 3 - (x + y).natAbs else 0
    proximity := 6 - y.natAbs
    closure := (if same then 0 else 1) + (if shrinks x y then 1 else 0) }

def assess (p q r : SpelledPitch) : Profile :=
  profile (Interval.between p q).chromatic (Interval.between q r).chromatic

theorem assess_transpose (i : Interval) (p q r : SpelledPitch) :
    assess (i.applyTo p) (i.applyTo q) (i.applyTo r) = assess p q r := by
  simp [assess, Interval.between, Interval.applyTo]

theorem tritone_ambiguous (x y : ℤ) (h : x.natAbs = 6) :
    (profile x y).registralDirection = none ∧
    (profile x y).intervallicDifference = none := by
  simp [profile, prediction, h]

theorem small_continuation (x y : ℤ) (h : x.natAbs ≤ 5) :
    (profile x y).registralDirection = some true ↔ direction x = direction y := by
  simp [profile, prediction, h]

theorem large_closure (x y : ℤ) (h : 7 ≤ x.natAbs) (hd : direction x ≠ direction y)
    (hs : y.natAbs + 2 < x.natAbs) :
    (profile x y).registralDirection = some true ∧
    (profile x y).intervallicDifference = some true ∧ (profile x y).closure = 2 := by
  have hn : ¬ x.natAbs ≤ 5 := by omega
  simp [profile, prediction, shrinks, tolerance, hn, h, hd, hs]

theorem exact_return (x : ℤ) (hx : x ≠ 0) : (profile x (-x)).registralReturn = 3 := by
  have h : (x < 0 ∧ 0 < -x) ∨ (-x < 0 ∧ 0 < x) := by omega
  simp only [profile, ite_eq_left h, add_neg_cancel, Int.natAbs_zero, Nat.sub_zero]

theorem return_excludes_shrinking (x y : ℤ) (h : 0 < (profile x y).registralReturn) :
    shrinks x y = false := by
  have ht : 2 ≤ tolerance x y := by unfold tolerance; split <;> decide
  change 0 < (if (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) then 3 - (x + y).natAbs else 0) at h
  split at h <;> simp only [shrinks, decide_eq_false_iff_not] <;> omega

theorem proximity_anti (x y z : ℤ) (h : y.natAbs ≤ z.natAbs) :
    (profile x z).proximity ≤ (profile x y).proximity := by
  change 6 - z.natAbs ≤ 6 - y.natAbs
  omega

theorem cde_continues :
    assess ⟨.C, 0, 4⟩ ⟨.D, 0, 4⟩ ⟨.E, 0, 4⟩ = ⟨some true, some true, 0, 4, 0⟩ := by decide

theorem cdc_reverses :
    assess ⟨.C, 0, 4⟩ ⟨.D, 0, 4⟩ ⟨.C, 0, 4⟩ = ⟨some false, some true, 3, 4, 1⟩ := by decide

theorem caf_closes :
    assess ⟨.C, 0, 4⟩ ⟨.A, 0, 4⟩ ⟨.F, 0, 4⟩ = ⟨some true, some true, 0, 2, 2⟩ := by decide

theorem cab_continues_leap :
    assess ⟨.C, 0, 4⟩ ⟨.A, 0, 4⟩ ⟨.B, 0, 4⟩ = ⟨some false, some true, 0, 4, 1⟩ := by decide

end Musiclib.Expectation.Narmour
