import Math.Acoustics.Criteria
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

noncomputable section
open Musiclib.Core
namespace Musiclib.Acoustics.Criteria

theorem comparison {ι : Type} {f g : ι → ℝ} (hg : Summable g)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ g i) : Summable f ∧ ∀ s : Finset ι,
    |(∑' i, f i) - ∑ i ∈ s, f i| ≤ (∑' i, g i) - ∑ i ∈ s, g i := by
  have hs : Summable f := Summable.of_norm_bounded hg fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf i).1]
    exact (hf i).2
  refine ⟨hs, fun s ↦ ?_⟩
  have h := (hg.sub hs).sum_le_tsum s (fun i _ ↦ sub_nonneg.mpr (hf i).2)
  rw [Finset.sum_sub_distrib, hg.tsum_sub hs] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (hs.sum_le_tsum s fun i _ ↦ (hf i).1))]
  linarith

def amplitude (p : ℕ → Partial) (i : ℕ) := (p i).2.val

def weighted (p q : ℕ → Partial) (k : Partial → Partial → ℝ) (z : ℕ × ℕ) :=
  k (p z.1) (q z.2)

def TailBound (p q : ℕ → Partial) (k : Partial → Partial → ℝ) : Prop :=
  Summable (weighted p q k) ∧ ∀ m n : ℕ,
    |(∑' z, weighted p q k z) -
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, k (p i) (q j)| ≤
    (∑' i, amplitude p i) * (∑' j, amplitude q j) -
      (∑ i ∈ Finset.range m, amplitude p i) * (∑ j ∈ Finset.range n, amplitude q j)

theorem rectangular_tail {p q : ℕ → Partial} (hp : Summable (amplitude p))
    (hq : Summable (amplitude q)) {k : Partial → Partial → ℝ}
    (hk : ∀ a b, 0 ≤ k a b ∧ k a b ≤ a.2.val * b.2.val) : TailBound p q k := by
  have hab := hp.mul_of_nonneg hq (fun i ↦ (p i).2.2.le) (fun j ↦ (q j).2.2.le)
  obtain ⟨hs, err⟩ := comparison (f := weighted p q k) hab (fun z ↦ hk (p z.1) (q z.2))
  refine ⟨hs, fun m n ↦ ?_⟩
  have h := err (Finset.range m ×ˢ Finset.range n)
  rw [Finset.sum_product, Finset.sum_product, ← tsum_mul_tsum_of_summable_norm hp.norm hq.norm,
    ← Finset.sum_mul_sum] at h
  exact h

def roughPair (B : Band) (r : Frequency) (p q : Partial) : ℝ :=
  roughness B p (r * q.1, q.2)

theorem rough_tail {p q : ℕ → Partial} (hp : Summable (amplitude p))
    (hq : Summable (amplitude q)) (B : Band) (r : Frequency) :
    TailBound p q (roughPair B r) := by
  apply rectangular_tail hp hq
  intro a b
  refine ⟨roughness_nonneg B a (r * b.1, b.2), ?_⟩
  have hgap : 0 ≤ gap B a.1.val (r.val * b.1.val) :=
    mul_nonneg (div_nonneg B.peak_pos.le (add_nonneg (mul_nonneg B.slope
      (le_min a.1.2.le (mul_pos r.2 b.1.2).le)) B.intercept.le)) (abs_nonneg _)
  apply mul_le_of_le_one_right (mul_pos a.2.2 b.2.2).le
  exact (sub_le_self _ (Real.exp_pos _).le).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr B.bpos.le) hgap))

def harmonicPair (m n : ℕ) (r : ℝ) (p q : Partial) : ℝ :=
  p.2.val * q.2.val * Real.exp (-((m * p.1.val - n * (r * q.1.val)) ^ 2))

theorem harmonic_tail {p q : ℕ → Partial} (hp : Summable (amplitude p))
    (hq : Summable (amplitude q)) (m n : ℕ) (r : ℝ) : TailBound p q (harmonicPair m n r) := by
  apply rectangular_tail hp hq
  intro a b
  have ha := (mul_pos a.2.2 b.2.2).le
  exact ⟨mul_nonneg ha (Real.exp_pos _).le, mul_le_of_le_one_right ha
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))⟩

theorem rough_finite (B : Band) (r : Frequency) (s t : Spectrum) :
    (∑ p ∈ s.partials, ∑ q ∈ t.partials, roughPair B r p q) = crossCurve B s t r.val := rfl

theorem harmonic_finite (m n : ℕ) (r : ℝ) (s t : Spectrum) :
    (∑ p ∈ s.partials, ∑ q ∈ t.partials, harmonicPair m n r p q) = harmonicity m n s t r := rfl

end Musiclib.Acoustics.Criteria
