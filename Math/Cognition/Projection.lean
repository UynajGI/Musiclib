import Core.Time
import Math.Cognition.InfoTheory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace Musiclib.Cognition.InfoTheory
open Real
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def Distribution.push (p : Distribution α) (f : α → β) : Distribution β where
  prob y := ∑ x, if f x = y then p.prob x else 0
  nonneg _ := Finset.sum_nonneg fun x _ ↦ by split <;> simp [p.nonneg]
  total := by rw [Finset.sum_comm]; simp [p.total]

theorem Distribution.integrate (p : Distribution α) (f : α → β) (g : β → ℝ) :
    (∑ y, (p.push f).prob y * g y) = ∑ x, p.prob x * g (f x) := by
  simp only [push, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem Distribution.push_comp (p : Distribution α) (f : α → β) (g : β → γ) :
    ((p.push f).push g).prob = (p.push (g ∘ f)).prob := by
  funext y
  simpa [push, Function.comp_def, mul_ite] using
    p.integrate f (fun z ↦ if g z = y then 1 else 0)

theorem Distribution.le_push (p : Distribution α) (f : α → β) (x : α) :
    p.prob x ≤ (p.push f).prob (f x) := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun y ↦ if f y = f x then p.prob y else 0)
    (fun y _ ↦ by split <;> simp [p.nonneg]) (Finset.mem_univ x)
  simpa [push] using h

theorem Distribution.push_pos (p : Distribution α) (f : α → β) (y : β) :
    0 < (p.push f).prob y ↔ ∃ x, f x = y ∧ 0 < p.prob x := by
  constructor
  · intro h
    by_contra! none
    apply h.ne'
    apply Finset.sum_eq_zero
    intro x _
    split
    · exact le_antisymm (none x ‹f x = y›) (p.nonneg x)
    · rfl
  · rintro ⟨x, rfl, hx⟩
    exact hx.trans_le (p.le_push f x)

theorem Covers.push {p q : Distribution α} (h : Covers p q) (f : α → β) :
    Covers (p.push f) (q.push f) := by
  intro y hy
  obtain ⟨x, rfl, hx⟩ := (p.push_pos f y).mp hy
  exact (h x hx).trans_le (q.le_push f x)

def conditionalEntropy (p : Distribution α) (f : α → β) : ℝ :=
  -(∑ x, p.prob x * log (p.prob x / (p.push f).prob (f x))) / log 2

theorem entropy_chain (p : Distribution α) (f : α → β) :
    entropy p = entropy (p.push f) + conditionalEntropy p f := by
  have point (x : α) : p.prob x * log (p.prob x / (p.push f).prob (f x)) =
      p.prob x * log (p.prob x) - p.prob x * log ((p.push f).prob (f x)) := by
    rcases (p.nonneg x).eq_or_lt with h | h
    · simp [← h]
    rw [log_div h.ne' (h.trans_le (p.le_push f x)).ne', mul_sub]
  unfold entropy conditionalEntropy
  rw [p.integrate f (fun y ↦ log ((p.push f).prob y))]
  simp_rw [point]
  rw [Finset.sum_sub_distrib]
  ring

theorem entropy_projection (p : Distribution α) (f : α → β) : entropy (p.push f) ≤ entropy p := by
  unfold entropy
  rw [p.integrate f (fun y ↦ log ((p.push f).prob y))]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro x _
  rcases (p.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_left (log_le_log hx (p.le_push f x)) hx.le

theorem entropy_projection_eq (p : Distribution α) (f : α → β) :
    entropy (p.push f) = entropy p ↔ ∀ x, 0 < p.prob x → (p.push f).prob (f x) = p.prob x := by
  unfold entropy
  rw [p.integrate f (fun y ↦ log ((p.push f).prob y))]
  constructor
  · intro he x hx
    by_contra ne
    have lt := (p.le_push f x).lt_of_ne (Ne.symm ne)
    have strict : (∑ y, p.prob y * log (p.prob y)) <
        ∑ y, p.prob y * log ((p.push f).prob (f y)) := by
      refine Finset.sum_lt_sum ?_ ⟨x, Finset.mem_univ _,
        mul_lt_mul_of_pos_left (log_lt_log hx lt) hx⟩
      intro y _
      rcases (p.nonneg y).eq_or_lt with hy | hy
      · simp [← hy]
      exact mul_le_mul_of_nonneg_left (log_le_log hy (p.le_push f y)) hy.le
    exact (div_lt_div_of_pos_right (neg_lt_neg strict) (log_pos (by norm_num : (1 : ℝ) < 2))).ne he
  · intro h
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    rw [h x hx]

def mode (p : Distribution α) (x : α) := ∀ y, p.prob y ≤ p.prob x

theorem projected_mode (p : Distribution α) (f : α → β) (x : α)
    (hx : 0 < p.prob x) (lossless : entropy (p.push f) = entropy p) :
    mode (p.push f) (f x) ↔ mode p x := by
  have eq := (entropy_projection_eq p f).mp lossless
  constructor
  · intro h y
    exact (p.le_push f y).trans ((h (f y)).trans (eq x hx).le)
  · intro h y
    rcases ((p.push f).nonneg y).eq_or_lt with hy | hy
    · exact hy.ge.trans ((p.push f).nonneg _)
    obtain ⟨z, rfl, hz⟩ := (p.push_pos f y).mp hy
    rw [eq z hz, eq x hx]
    exact h z

def readings : Distribution (Fin 3) where
  prob i := if i = 0 then 5 / 12 else if i = 1 then 4 / 12 else 3 / 12
  nonneg i := by split_ifs <;> norm_num
  total := by norm_num [Fin.sum_univ_succ]

def scoreOf (i : Fin 3) := decide (i ≠ 0)

theorem merged_readings :
    mode readings 0 ∧ readings.prob 2 < readings.prob 1 ∧ readings.prob 1 < readings.prob 0 ∧
    (readings.push scoreOf).prob true = 7 / 12 ∧ ¬ mode (readings.push scoreOf) (scoreOf 0) := by
  refine ⟨?_, ?_, ?_, ?_, fun h ↦ ?_⟩
  · intro i
    fin_cases i <;> norm_num [readings]
  · norm_num [readings]
  · norm_num [readings]
  · norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf, readings]
  · have := h true
    norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf, readings] at this

theorem reading_costs :
    -log (readings.prob 0) < -log (readings.prob 1) ∧
    -log (readings.prob 1) < -log (readings.prob 2) := by
  exact ⟨neg_lt_neg (log_lt_log (by norm_num [readings]) merged_readings.2.2.1),
    neg_lt_neg (log_lt_log (by norm_num [readings]) merged_readings.2.1)⟩

theorem entropy_injective (p : Distribution α) {f : α → β} (h : Function.Injective f) :
    entropy (p.push f) = entropy p := by
  apply (entropy_projection_eq _ _).mpr
  intro x _
  simp [Distribution.push, h.eq_iff]

theorem entropy_collision (p : Distribution α) (f : α → β) {x y : α}
    (hx : 0 < p.prob x) (hy : 0 < p.prob y) (ne : p.prob x ≠ p.prob y) (eq : f x = f y) :
    entropy (p.push f) < entropy p := by
  refine (entropy_projection p f).lt_of_ne fun h ↦ ne ?_
  have e := (entropy_projection_eq p f).mp h
  exact (e x hx).symm.trans ((congrArg (p.push f).prob eq).trans (e y hy))

namespace Listening
open Musiclib.Core

def note (i : Fin 3) : SpelledPitch × Duration :=
  if i = 0 then (⟨.E, 0, 4⟩, 1) else if i = 1 then (⟨.D, 0, 4⟩, 2) else (⟨.D, 0, 5⟩, 3)

def distance (i : Fin 3) : Fin 16 :=
  ⟨(Interval.between ⟨.C, 0, 4⟩ (note i).1).chromatic.natAbs,
    by revert i; decide +kernel⟩

theorem observations :
    entropy (readings.push distance) = entropy readings ∧
    entropy (readings.push fun i ↦ (note i).1.pitchClass) < entropy readings ∧
    entropy (readings.push fun i ↦ decide (1 < (note i).2)) < entropy readings := by
  refine ⟨entropy_injective _ ?_, ?_, ?_⟩
  · intro i j
    revert i j
    decide +kernel
  · exact entropy_collision _ _ (x := 1) (y := 2) (by norm_num [readings])
      (by norm_num [readings]) merged_readings.2.1.ne' (by decide +kernel)
  · exact entropy_collision _ _ (x := 1) (y := 2) (by norm_num [readings])
      (by norm_num [readings]) merged_readings.2.1.ne' (by decide +kernel)

end Listening
end Musiclib.Cognition.InfoTheory
