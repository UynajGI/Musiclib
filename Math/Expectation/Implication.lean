import Core.Pitch
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.CongrExclamation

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

theorem profile_neg (x y : ℤ) : profile (-x) (-y) = profile x y := by
  have d (z : ℤ) : direction (-z) = -direction z := by
    unfold direction
    split_ifs <;> omega
  have r : ((-x < 0 ∧ 0 < -y) ∨ (-y < 0 ∧ 0 < -x)) ↔
      ((x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x)) := by omega
  simp only [profile, similar, shrinks, tolerance, d, neg_inj, r, ← neg_add, Int.natAbs_neg]
  congr!

theorem profile_scale (x y k : ℤ) (hk : 0 < k) :
    let a := k.natAbs * x.natAbs
    let b := k.natAbs * y.natAbs
    let s := decide (direction x = direction y)
    let u := tolerance x y
    let h := decide (b + u < a)
    profile (k*x) (k*y) =
      ⟨prediction a s (!s), prediction a (decide (a ≤ b + u ∧ b ≤ a + u)) h,
        if (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) then 3 - k.natAbs * (x+y).natAbs else 0,
        6 - b, (if s then 0 else 1) + (if h then 1 else 0)⟩ := by
  have pos (z : ℤ) : 0 < k*z ↔ 0 < z := by
    exact ⟨fun h ↦ lt_of_not_ge fun e ↦ h.not_ge (mul_nonpos_of_nonneg_of_nonpos hk.le e),
      mul_pos hk⟩
  have neg (z : ℤ) : k*z < 0 ↔ z < 0 := by
    exact ⟨fun h ↦ lt_of_not_ge fun e ↦ h.not_ge (mul_nonneg hk.le e), mul_neg_of_pos_of_neg hk⟩
  simp only [profile, similar, shrinks, tolerance, direction, pos, neg, ← mul_add,
    Int.natAbs_mul]
  congr!

theorem enlarged : profile (-3) 1 = ⟨some false, some true, 1, 5, 1⟩ ∧
    profile (-6) 2 = ⟨none, none, 0, 4, 2⟩ := by decide

variable {α : Type*}

def bestCuts (s : Finset α) (score : α → ℕ) :=
  s.filter fun x ↦ ∀ y ∈ s, score y ≤ score x

theorem best_exists (s : Finset α) (hs : s.Nonempty) (score : α → ℕ) :
    (bestCuts s score).Nonempty := by
  obtain ⟨x, hx, h⟩ := s.exists_max_image score hs
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, h⟩⟩

theorem tied {s : Finset α} {score : α → ℕ} {x y : α} (hx : x ∈ bestCuts s score)
    (hy : y ∈ s) : y ∈ bestCuts s score ↔ score y = score x := by
  obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
  exact ⟨fun h ↦ le_antisymm (b y hy) ((Finset.mem_filter.mp h).2 x a),
    fun e ↦ Finset.mem_filter.mpr ⟨hy, fun i hi ↦ (b i hi).trans_eq e.symm⟩⟩

def cutScore (xs : List ℕ) := (xs.map fun i ↦ if i = 2 then 3 else 2).sum

theorem greedy_fails : cutScore [1] < cutScore [2] ∧ cutScore [3] < cutScore [2] ∧
    [2] ∉ bestCuts {[], [1], [2], [3], [1,3]} cutScore := by
  refine ⟨by decide, by decide, fun h ↦ ?_⟩
  exact (by decide : ¬ cutScore [1,3] ≤ cutScore [2])
    ((Finset.mem_filter.mp h).2 [1,3] (by simp))

def preferenceScore (rules : List (α → ℕ)) (x : α) := (rules.map (· x)).sum

def locallyBest (legal : α → Prop) (adjacent : α → α → Prop) (score : α → ℕ) (x : α) :=
  legal x ∧ ∀ y, legal y → adjacent x y → score y ≤ score x

theorem preferences (s : Finset α) (hs : s.Nonempty) (rules : List (α → ℕ)) :
    ∃ x ∈ bestCuts s (preferenceScore rules), ∀ y ∈ s,
      y ∈ bestCuts s (preferenceScore rules) ↔ preferenceScore rules y = preferenceScore rules x := by
  obtain ⟨x, hx⟩ := best_exists s hs (preferenceScore rules)
  exact ⟨x, hx, fun _ hy ↦ tied hx hy⟩

namespace FourNotes

abbrev Cuts := Bool × Bool × Bool

def legal (x : Cuts) : Bool := !(x.1 && x.2.1 || x.2.1 && x.2.2)

def chosen (x : Cuts) (a b c : ℕ) :=
  (if x.1 then a else 0) + (if x.2.1 then b else 0) + (if x.2.2 then c else 0)

def added (x y : Cuts) := chosen y (!x.1).toNat (!x.2.1).toNat (!x.2.2).toNat

def adjacent (x y : Cuts) := added x y ≤ 1 ∧ added y x ≤ 1

def leaps (a b c d : ℤ) (x : Cuts) := chosen x (b-a).natAbs (c-b).natAbs (d-c).natAbs

def rules : List (Cuts → ℕ) := [leaps 60 62 63 65, fun x ↦ chosen x 0 2 0]

def middle : Cuts := (false,true,false)
def outside : Cuts := (true,false,true)

theorem local_failure :
    locallyBest (fun x ↦ legal x = true) adjacent (preferenceScore rules) middle ∧
    legal outside = true ∧ preferenceScore rules middle = 3 ∧
    preferenceScore rules outside = 4 ∧
    ¬ (∀ y, legal y = true → preferenceScore rules y ≤ preferenceScore rules middle) := by
  refine ⟨⟨rfl, ?_⟩, rfl, by decide, by decide, fun h ↦ ?_⟩
  · rintro ⟨a,b,c⟩
    unfold adjacent
    cases a <;> cases b <;> cases c <;> decide +kernel
  · exact (by decide : ¬ preferenceScore rules outside ≤ preferenceScore rules middle)
      (h outside rfl)

end FourNotes
end Musiclib.Expectation.Narmour
