import Math.SetTheory.Basic
import Math.Rhythm.Vuza
import Mathlib.Analysis.Fourier.ZMod

noncomputable section
namespace Musiclib.Math.SetTheory
open Musiclib.Core ZMod AddChar
open scoped ComplexConjugate Pointwise

variable {n : ℕ} [NeZero n]

def pulse (A : Finset (ZMod n)) (x : ZMod n) : ℂ := if x ∈ A then 1 else 0

def pairCount (A B : Finset (ZMod n)) (f : ZMod n → ZMod n) : ℕ :=
  (Finset.univ.filter fun x ↦ x ∈ A ∧ f x ∈ B).card

theorem pairCount_sum (A B : Finset (ZMod n)) (f : ZMod n → ZMod n) :
    (pairCount A B f : ℂ) = ∑ x, pulse A x * pulse B (f x) := by
  unfold pairCount
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ A <;> simp [pulse, h]

def correlation (A : Finset (ZMod n)) (t : ZMod n) := pairCount A A (fun x ↦ x + t)

def convolution (A B : Finset (ZMod n)) (t : ZMod n) := pairCount A B (fun x ↦ t - x)

theorem dft_convolution (A B : Finset (ZMod n)) (k : ZMod n) :
    dft (fun t ↦ (convolution A B t : ℂ)) k = dft (pulse A) k * dft (pulse B) k := by
  simp only [dft_apply, convolution, pairCount_sum, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
  change _ = stdAddChar (-((x + y) * k)) * (pulse A x * pulse B (x + y - x))
  rw [add_sub_cancel_left, add_mul, neg_add, map_add_eq_mul]
  ring

private theorem conj_char (x : ZMod n) : conj (stdAddChar (-x)) = stdAddChar x := by
  rw [stdAddChar_apply, stdAddChar_apply, map_neg_eq_inv, Circle.coe_inv_eq_conj]
  simp

theorem dft_correlation (A : Finset (ZMod n)) (k : ZMod n) :
    dft (fun t ↦ (correlation A t : ℂ)) k = (↑(‖dft (pulse A) k‖ ^ 2) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  have realPulse (x : ZMod n) : conj (pulse A x) = pulse A x := by
    unfold pulse
    split <;> simp
  simp only [dft_apply, correlation, pairCount_sum, smul_eq_mul, map_sum, map_mul,
    conj_char, realPulse]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t ↦ ?_
  change _ = stdAddChar (x * k) * pulse A x *
    (stdAddChar (-((x + t) * k)) * pulse A (x + t))
  rw [show -(t * k) = x * k + -((x + t) * k) by ring, map_add_eq_mul]
  ring

theorem homometric_iff (A B : Finset (ZMod n)) :
    (∀ t, correlation A t = correlation B t) ↔ ∀ k, ‖dft (pulse A) k‖ = ‖dft (pulse B) k‖ := by
  constructor
  · intro h k
    have e := dft_correlation A k
    rw [funext h, dft_correlation, Complex.ofReal_inj] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e.symm
  · intro h t
    have e : (fun x ↦ (correlation A x : ℂ)) = fun x ↦ (correlation B x : ℂ) := by
      apply dft.injective
      funext k
      rw [dft_correlation, dft_correlation, h]
    exact_mod_cast congrFun e t

theorem correlation_twelve (A : PcSet) (k : PitchClass12) :
    correlation A k = directedCount A k := by
  rw [← directedCount_neg, directedCount, correlation, pairCount]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_smul_finset, T_smul]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨x + k, h, by abel⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

theorem spectral_tetrachords :
    let A : PcSet := {0, 1, 4, 6}
    let B : PcSet := {0, 1, 3, 7}
    (∀ k, ‖dft (pulse A) k‖ = ‖dft (pulse B) k‖) ∧ (∀ g : TI, g • A ≠ B) := by
  refine ⟨(homometric_iff _ _).mp ?_, directed_tetrachords.2⟩
  intro k
  rw [correlation_twelve, correlation_twelve]
  exact (directed_tetrachords.1 k).2

private theorem dft_constant (m : ℕ) (k : ZMod n) :
    dft (fun _ : ZMod n ↦ (m : ℂ)) k = if k = 0 then (n : ℂ) * m else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [dft_apply_zero, ZMod.card]
  simp only [dft_apply, smul_eq_mul, ← Finset.sum_mul, ite_eq_right hk]
  have h : ∑ i : ZMod n, stdAddChar (-k * i) = 0 :=
    sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n (neg_ne_zero.mpr hk))
  simp only [neg_mul, mul_comm k] at h
  rw [h, zero_mul]

theorem spectral_cover (A B : Finset (ZMod n)) (m : ℕ) :
    (∀ t, convolution A B t = m) ↔ A.card * B.card = n * m ∧
      ∀ k : ZMod n, k ≠ 0 → dft (pulse A) k * dft (pulse B) k = 0 := by
  have atZero (S : Finset (ZMod n)) : dft (pulse S) 0 = (S.card : ℂ) := by
    rw [dft_apply_zero]
    simp [pulse]
  constructor
  · intro h
    have e (k : ZMod n) := dft_convolution A B k
    simp only [h, dft_constant] at e
    constructor
    · have h0 := e 0
      rw [ite_eq_left rfl, atZero, atZero] at h0
      exact_mod_cast h0.symm
    · intro k hk
      exact (e k).symm.trans (ite_eq_right hk)
  · rintro ⟨hc, hz⟩ t
    have e : (fun x ↦ (convolution A B x : ℂ)) = fun _ : ZMod n ↦ (m : ℂ) := by
      apply dft.injective
      funext k
      rw [dft_convolution, dft_constant]
      split_ifs with hk
      · subst k
        rw [atZero, atZero]
        exact_mod_cast hc
      · exact hz k hk
    exact_mod_cast congrFun e t

open Musiclib.Math.Rhythm.Vuza

theorem tiling_iff_convolution (A B : Finset (ZMod n)) :
    Tiling A B ↔ ∀ t, convolution A B t = 1 := by
  rw [tiling_iff_unique]
  apply forall_congr'
  intro t
  simp only [convolution, pairCount, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have right (p : A × B) (hp : p.1.val + p.2.val = t) : t - p.1.val = p.2.val := by
    rw [← hp, add_sub_cancel_left]
  have total (x : ZMod n) : x + (t - x) = t := by abel
  constructor
  · rintro ⟨p, hp, uniq⟩
    refine ⟨p.1.val, ⟨p.1.property, by rw [right p hp]; exact p.2.property⟩, ?_⟩
    rintro x ⟨hx, hy⟩
    exact congrArg (fun q : A × B ↦ q.1.val)
      (uniq (⟨x, hx⟩, ⟨t - x, hy⟩) (total x))
  · rintro ⟨x, ⟨hx, hy⟩, uniq⟩
    refine ⟨(⟨x, hx⟩, ⟨t - x, hy⟩), total x, ?_⟩
    intro p hp
    have eq : p.1.val = x := uniq p.1.val ⟨p.1.property, by rw [right p hp]; exact p.2.property⟩
    exact Prod.ext (Subtype.ext eq) (Subtype.ext ((right p hp).symm.trans (by rw [eq])))

theorem spectral_tiling (A B : Finset (ZMod n)) :
    Tiling A B ↔ A.card * B.card = n ∧
      ∀ k : ZMod n, k ≠ 0 → dft (pulse A) k * dft (pulse B) k = 0 := by
  rw [tiling_iff_convolution, spectral_cover, mul_one]

theorem tiling_examples :
    Tiling ({0, 1} : Finset (ZMod 4)) {0, 2} ∧
    (∀ t : ZMod 4, convolution {0, 1} Finset.univ t = 2) ∧
    ¬ Tiling ({0, 1} : Finset (ZMod 4)) {0, 1} := by
  simp only [tiling_iff_convolution]
  decide +kernel

def weighted (w : ZMod n → ℤ) (t : ZMod n) : ℤ := ∑ x, w x * w (x + t)

theorem weighted_complement (w : ZMod n → ℤ) (m : ℤ) (t : ZMod n) :
    weighted (fun x ↦ m - w x) t = n * m ^ 2 - 2 * m * (∑ x, w x) + weighted w t := by
  have shift : (∑ x, w (x + t)) = ∑ x, w x :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ ↦ rfl)
  have term (x : ZMod n) : (m - w x) * (m - w (x + t)) =
      m ^ 2 - m * w x - m * w (x + t) + w x * w (x + t) := by ring
  simp only [weighted, term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem dft_weighted (w : ZMod n → ℤ) (k : ZMod n) :
    dft (fun t ↦ (weighted w t : ℂ)) k = (↑(‖dft (fun x ↦ (w x : ℂ)) k‖ ^ 2) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [dft_apply, weighted, Int.cast_sum, Int.cast_mul, smul_eq_mul, map_sum, map_mul,
    conj_char, map_intCast]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t ↦ ?_
  change _ = stdAddChar (x * k) * (w x : ℂ) *
    (stdAddChar (-((x + t) * k)) * (w (x + t) : ℂ))
  rw [show -(t * k) = x * k + -((x + t) * k) by ring, map_add_eq_mul]
  ring

private def weight (A : Finset (ZMod n)) (x : ZMod n) : ℤ := if x ∈ A then 1 else 0

private theorem weighted_indicator (A : Finset (ZMod n)) (t : ZMod n) :
    weighted (weight A) t = (correlation A t : ℤ) := by
  unfold weighted correlation pairCount
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ A <;> simp [weight, h]

theorem correlation_complement (A : Finset (ZMod n)) (t : ZMod n) :
    (correlation Aᶜ t : ℤ) = n - 2 * (A.card : ℤ) + correlation A t := by
  have flip : weight Aᶜ = fun x ↦ 1 - weight A x := by
    funext x
    by_cases h : x ∈ A <;> simp [weight, h]
  have mass : (∑ x, weight A x) = (A.card : ℤ) := by
    simp [weight, Finset.sum_boole]
  rw [← weighted_indicator, flip, weighted_complement, mass, weighted_indicator]
  ring

theorem half_complement (A : Finset (ZMod n)) (h : n = 2 * A.card) (t : ZMod n) :
    correlation Aᶜ t = correlation A t := by
  have := correlation_complement A t
  omega

theorem distinct_complement :
    let A : PcSet := {0, 1, 2, 3, 5, 6}
    (∀ t, correlation Aᶜ t = correlation A t) ∧ ∀ g : TI, g • A ≠ Aᶜ := by
  exact ⟨half_complement _ (by decide +kernel), by decide +kernel⟩

end Musiclib.Math.SetTheory
