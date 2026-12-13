import Math.Sound.Waves
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open Real MeasureTheory
namespace Musiclib.Sound.Waves

private def primitive (k : ℝ) : ℝ → ℝ := fun x ↦ if k = 0 then x else sin (k * x) / k

private theorem primitive_deriv (k x : ℝ) : HasDerivAt (primitive k) (cos (k * x)) x := by
  by_cases hk : k = 0
  · subst k
    have he : primitive 0 = fun y : ℝ ↦ y := by
      funext y
      simp [primitive]
    rw [he]
    simpa using hasDerivAt_id' x
  · have h : HasDerivAt (fun t ↦ k * t) k x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul k
    have he : primitive k = fun y : ℝ ↦ sin (k * y) / k := by
      funext y
      simp [primitive, hk]
    rw [he]
    simpa only [mul_div_cancel_right₀ _ hk] using h.sin.div_const k

private theorem integral_modes (k : ℕ → ℝ) (L d a : ℝ) (j : ℤ) (hj : 2 * d = j * π)
    (pos : ∀ n, 0 < k n) (hk : ∀ n : ℕ, k n * L = n * π + d)
    (n m : ℕ) (f : ℝ → ℝ) (hc : Continuous f)
    (h : ∀ x, f x = (cos ((k n - k m) * x) + a * cos ((k n + k m) * x)) / 2) :
    (∫ x in (0 : ℝ)..L, f x) = if n = m then L / 2 else 0 := by
  let F (x : ℝ) := (primitive (k n - k m) x + a * primitive (k n + k m) x) / 2
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    rw [h x]
    exact ((primitive_deriv (k n - k m) x).add
      ((primitive_deriv (k n + k m) x).const_mul a)).div_const 2
  have diff : (k n - k m) * L = ((n : ℤ) - (m : ℤ) : ℤ) * π := by
    rw [sub_mul, hk, hk]
    push_cast
    ring
  have sum : (k n + k m) * L = ((n : ℤ) + (m : ℤ) + j : ℤ) * π := by
    rw [add_mul, hk, hk]
    push_cast
    linarith
  have e : k n - k m = 0 ↔ n = m := by
    constructor
    · intro he
      rw [he, zero_mul] at diff
      have he' := (mul_eq_zero.mp diff.symm).resolve_right Real.pi_pos.ne'
      have hnm : (n : ℤ) - (m : ℤ) = 0 := by exact_mod_cast he'
      omega
    · rintro rfl
      exact sub_self _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable _ _)]
  have hpos := (add_pos (pos n) (pos m)).ne'
  simp only [F, primitive, e, ite_eq_right hpos, diff, sum, sin_int_mul_pi,
    mul_zero, sin_zero, zero_div, ite_self, add_zero, sub_zero]
  split <;> norm_num

theorem full_orthogonal {L : ℝ} (hl : 0 < L) (n m : ℕ) :
    (∫ x in (0 : ℝ)..L, tone (full L n) 0 x * tone (full L m) 0 x) =
      if n = m then L / 2 else 0 := by
  refine integral_modes (full L) L π (-1) 2 (by norm_num) ?_ ?_ n m _ ?_ ?_
  · intro i
    unfold full
    positivity
  · intro i
    rw [full, div_mul_cancel₀ _ hl.ne']
    ring
  · unfold tone
    fun_prop
  · intro x
    simp only [tone, add_zero, sub_mul, add_mul, cos_sub, cos_add]
    ring

theorem half_orthogonal {L : ℝ} (hl : 0 < L) (n m : ℕ) :
    (∫ x in (0 : ℝ)..L, tone (half L n) (π / 2) x * tone (half L m) (π / 2) x) =
      if n = m then L / 2 else 0 := by
  refine integral_modes (half L) L (π / 2) 1 1 (by push_cast; ring) ?_ ?_ n m _ ?_ ?_
  · intro i
    unfold half
    positivity
  · intro i
    unfold half
    field_simp
  · unfold tone
    fun_prop
  · intro x
    simp only [tone, sin_add_pi_div_two, sub_mul, add_mul, cos_sub, cos_add]
    ring

end Musiclib.Sound.Waves
