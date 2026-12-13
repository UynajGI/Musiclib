import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # 有限语境的音乐预期与信息量

以比特为单位。零概率事件的惊奇度为正无穷，熵中它的期望贡献为零。
若模型遗漏真实支撑，则交叉熵和 KL 散度均取正无穷。
-/

noncomputable section
namespace Musiclib.Cognition.InfoTheory
open Real

structure Distribution (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

variable {α : Type*} [Fintype α]

theorem Distribution.le_one (p : Distribution α) (x : α) : p.prob x ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun y _ ↦ p.nonneg y) (Finset.mem_univ x)

abbrev Markov (α : Type*) [Fintype α] := α → Distribution α

structure ContextModel (α : Type*) [Fintype α] where
  maxOrder : ℕ
  fallback : Distribution α
  lookup : List α → Option (Distribution α)

/-- 查询最近的 k 个事件，查不到就从最旧一端缩短，到零阶使用先验。-/
def backoff (M : ContextModel α) (history : List α) : ℕ → Distribution α
  | 0 => M.fallback
  | k+1 => (M.lookup (history.reverse.take (k+1)).reverse).getD (backoff M history k)

def predict (M : ContextModel α) (history : List α) :=
  backoff M history (min M.maxOrder history.length)

def conditional (M : ContextModel α) (history : List α) (e : α) := (predict M history).prob e

def firstOrder (P : Markov α) (initial : Distribution α) : ContextModel α :=
  ⟨1,initial,fun xs ↦ xs.head?.map P⟩

theorem markov_step (P : Markov α) (p : Distribution α) (xs : List α) (x e : α) :
    conditional (firstOrder P p) (xs ++ [x]) e = (P x).prob e := by
  simp [conditional, predict, firstOrder, backoff]

def surprisal (p : Distribution α) (x : α) : WithTop ℝ :=
  if p.prob x = 0 then ⊤ else ↑(-Real.logb 2 (p.prob x))

theorem impossible {p : Distribution α} {x : α} (h : p.prob x = 0) : surprisal p x = ⊤ := by
  simp [surprisal,h]

def entropy (p : Distribution α) : ℝ := -(∑ x, p.prob x * log (p.prob x)) / log 2

def Covers (p q : Distribution α) := ∀ x, 0 < p.prob x → 0 < q.prob x

def crossFinite (p q : Distribution α) := -(∑ x, p.prob x * log (q.prob x)) / log 2

open scoped Classical in
def crossEntropy (p q : Distribution α) : WithTop ℝ :=
  if Covers p q then ↑(crossFinite p q) else ⊤

open scoped Classical in
def kl (p q : Distribution α) : WithTop ℝ :=
  if Covers p q then ↑(crossFinite p q - entropy p) else ⊤

theorem missing_support {p q : Distribution α} {x : α} (hp : 0 < p.prob x) (hq : q.prob x = 0) :
    crossEntropy p q = ⊤ ∧ kl p q = ⊤ := by
  have h : ¬ Covers p q := fun H ↦ (H x hp).ne' hq
  simp [crossEntropy,kl,h]

private theorem pointwise (p q : Distribution α) (h : Covers p q) (x : α) :
    p.prob x - q.prob x ≤ p.prob x * log (p.prob x) - p.prob x * log (q.prob x) := by
  rcases (p.nonneg x).eq_or_lt with hx|hx
  · simpa [← hx] using q.nonneg x
  have hq := h x hx
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hq hx)) hx.le
  rw [log_div hq.ne' hx.ne', sub_mul (q.prob x / p.prob x), div_mul_cancel₀ _ hx.ne'] at hl
  nlinarith

theorem cross_lower (p q : Distribution α) (h : Covers p q) : entropy p ≤ crossFinite p q := by
  have H := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ pointwise p q h x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.total, q.total] at H
  exact div_le_div_of_nonneg_right (by linarith) (log_pos (by norm_num : (1:ℝ) < 2)).le

theorem gibbs_inequality (p q : Distribution α) :
    ↑(entropy p) ≤ crossEntropy p q ∧ (0 : WithTop ℝ) ≤ kl p q := by
  by_cases h : Covers p q
  · have H := cross_lower p q h
    rw [crossEntropy, kl, ite_eq_left h, ite_eq_left h]
    exact ⟨WithTop.coe_le_coe.mpr H, WithTop.coe_le_coe.mpr (sub_nonneg.mpr H)⟩
  · simp [crossEntropy, kl, h]

def uniform (α : Type*) [Fintype α] [Nonempty α] : Distribution α where
  prob _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [hc]

theorem entropy_nonneg_and_bounded (p : Distribution α) :
    0 ≤ entropy p ∧ entropy p ≤ Real.logb 2 (Fintype.card α) := by
  have : Nonempty α := by
    by_contra! h
    have ht := p.total
    simp at ht
  constructor
  · apply div_nonneg _ (log_pos (by norm_num : (1:ℝ) < 2)).le
    exact neg_nonneg.mpr (Finset.sum_nonpos fun x _ ↦
      mul_nonpos_of_nonneg_of_nonpos (p.nonneg x) (Real.log_nonpos (p.nonneg x) (p.le_one x)))
  · have h : Covers p (uniform α) := by
      intro x _
      exact inv_pos.mpr (show (0:ℝ) < Fintype.card α by exact_mod_cast Fintype.card_pos)
    have H := cross_lower p (uniform α) h
    simpa [crossFinite, uniform, Real.log_inv, ← Finset.sum_mul, p.total, Real.logb] using H

theorem cross_strict (p q : Distribution α) (h : Covers p q) (x : α) (hne : p.prob x ≠ q.prob x) :
    entropy p < crossFinite p q := by
  have strict : p.prob x - q.prob x < p.prob x * log (p.prob x) - p.prob x * log (q.prob x) := by
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · have hq : 0 < q.prob x := (q.nonneg x).lt_of_ne (hx.trans_ne hne)
      simpa [← hx] using hq
    have hq := h x hx
    have ne : q.prob x / p.prob x ≠ 1 := fun e ↦ hne ((div_eq_one_iff_eq hx.ne').mp e).symm
    have hl := mul_lt_mul_of_pos_right (Real.log_lt_sub_one_of_pos (div_pos hq hx) ne) hx
    rw [log_div hq.ne' hx.ne', sub_mul (q.prob x / p.prob x), div_mul_cancel₀ _ hx.ne'] at hl
    nlinarith
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun y _ ↦ pointwise p q h y)
    ⟨x, Finset.mem_univ x, strict⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.total, q.total] at hs
  exact div_lt_div_of_pos_right (by linarith) (log_pos (by norm_num : (1 : ℝ) < 2))

theorem entropy_max_iff [Nonempty α] (p : Distribution α) :
    entropy p = Real.logb 2 (Fintype.card α) ↔ p.prob = (uniform α).prob := by
  have hu : crossFinite p (uniform α) = Real.logb 2 (Fintype.card α) := by
    simp [crossFinite, uniform, log_inv, ← Finset.sum_mul, p.total, Real.logb]
  rw [← hu]
  constructor
  · intro he
    funext x
    by_contra ne
    have full : Covers p (uniform α) := fun _ _ ↦
      inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
    exact (cross_strict p _ full x ne).ne he
  · intro eq
    unfold entropy crossFinite
    rw [eq]

theorem entropy_pos_of_two {p : Distribution α} {x y : α} (hyx : y ≠ x)
    (hx : 0 < p.prob x) (hy : 0 < p.prob y) : 0 < entropy p := by
  classical
  have hlt : p.prob x < 1 := by
    rw [← p.total, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    exact lt_add_of_pos_right _ (Finset.sum_pos' (fun z _ ↦ p.nonneg z)
      ⟨y, Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩, hy⟩)
  have hsum := Finset.sum_lt_sum (s := Finset.univ)
    (f := fun z ↦ p.prob z * log (p.prob z)) (g := fun _ ↦ (0 : ℝ))
    (fun z _ ↦ mul_nonpos_of_nonneg_of_nonpos (p.nonneg z)
      (Real.log_nonpos (p.nonneg z) (p.le_one z)))
    ⟨x, Finset.mem_univ x, mul_neg_of_pos_of_neg hx (Real.log_neg hx hlt)⟩
  rw [Finset.sum_const_zero] at hsum
  exact div_pos (neg_pos.mpr hsum) (log_pos (by norm_num : (1 : ℝ) < 2))

theorem entropy_eq_zero_iff (p : Distribution α) :
    entropy p = 0 ↔ ∃ x, p.prob x = 1 ∧ ∀ y, y ≠ x → p.prob y = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ : ∃ x, 0 < p.prob x := by
      by_contra! hnone
      have ht := p.total
      rw [Finset.sum_eq_zero (fun z _ ↦ le_antisymm (hnone z) (p.nonneg z))] at ht
      exact zero_ne_one ht
    have hrest (y : α) (hyx : y ≠ x) : p.prob y = 0 := by
      apply le_antisymm _ (p.nonneg y)
      exact le_of_not_gt fun hy ↦ (entropy_pos_of_two hyx hx hy).ne' h
    refine ⟨x, ?_, hrest⟩
    have ht := p.total
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) (fun y _ ↦ hrest y)] at ht
    exact ht
  · rintro ⟨x, hx, hrest⟩
    have hz : (∑ y, p.prob y * log (p.prob y)) = 0 := by
      apply Finset.sum_eq_zero
      intro y _
      by_cases heq : y = x
      · simp [heq, hx]
      · simp [hrest y heq]
    simp [entropy, hz]

example : entropy (uniform Unit) = 0 := by
  apply (entropy_eq_zero_iff _).mpr
  exact ⟨(), by simp [uniform], fun y hy ↦ (hy (Subsingleton.elim _ _)).elim⟩

example : entropy (⟨fun b ↦ if b then 1 else 0, by intro b; cases b <;> simp,
    by simp⟩ : Distribution Bool) = 0 := by
  apply (entropy_eq_zero_iff _).mpr
  exact ⟨true, rfl, by intro b hb; cases b <;> simp_all⟩

example : 0 < entropy (uniform Bool) := by
  apply entropy_pos_of_two (x := false) (y := true) (by decide) <;> norm_num [uniform]

end Musiclib.Cognition.InfoTheory
