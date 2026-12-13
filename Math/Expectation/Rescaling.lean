import Math.Expectation.Implication
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Musiclib.Expectation.Narmour

variable {k : ℝ} {x y u v : ℤ}

private theorem scaled_sign (hk : 0 < k) (hx : (u : ℝ) = k * x) :
    (0 < u ↔ 0 < x) ∧ (u < 0 ↔ x < 0) := by
  have a : 0 < (u : ℝ) ↔ 0 < (x : ℝ) := by rw [hx, mul_pos_iff_of_pos_left hk]
  have b : (u : ℝ) < 0 ↔ (x : ℝ) < 0 := by
    rw [hx]
    exact ⟨fun h ↦ lt_of_not_ge fun hn ↦ h.not_ge (mul_nonneg hk.le hn), mul_neg_of_pos_of_neg hk⟩
  exact_mod_cast And.intro a b

private theorem scaled_size (hk : 0 < k) (hx : (u : ℝ) = k * x) :
    (u.natAbs : ℝ) = k * x.natAbs := by
  have cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    have a : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
    rw [← Int.cast_abs, ← a, Int.cast_natCast]
  rw [cast, cast, hx, abs_mul, abs_of_pos hk]

theorem profile_ratio (hk : 0 < k) (hx : (u : ℝ) = k * x) (hy : (v : ℝ) = k * y) :
    let s := decide (direction x = direction y)
    let a := u.natAbs
    let b := v.natAbs
    let t := tolerance x y
    let h := decide (b + t < a)
    profile u v =
      ⟨prediction a s (!s), prediction a (decide (a ≤ b + t ∧ b ≤ a + t)) h,
       if (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) then 3 - (u + v).natAbs else 0,
       6 - b, (if s then 0 else 1) + (if h then 1 else 0)⟩ := by
  obtain ⟨xp, xn⟩ := scaled_sign hk hx
  obtain ⟨yp, yn⟩ := scaled_sign hk hy
  simp only [profile, similar, shrinks, tolerance, direction, xp, xn, yp, yn]
  congr!

private theorem wider (hk : 1 ≤ k) (hx : (u : ℝ) = k * x) : x.natAbs ≤ u.natAbs := by
  have eq := scaled_size (lt_of_lt_of_le zero_lt_one hk) hx
  have le : (x.natAbs : ℝ) ≤ u.natAbs := eq.symm ▸
    le_mul_of_one_le_left (Nat.cast_nonneg x.natAbs) hk
  exact_mod_cast le

private theorem wider_gap (hk : 1 ≤ k) (hx : (u : ℝ) = k * x) (hy : (v : ℝ) = k * y)
    (t : ℕ) (e : y.natAbs + t < x.natAbs) : v.natAbs + t < u.natAbs := by
  have h : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have a : (y.natAbs : ℝ) + t < x.natAbs := by exact_mod_cast e
  have b : (v.natAbs : ℝ) + t < u.natAbs := by
    rw [scaled_size h hx, scaled_size h hy]
    have c := mul_lt_mul_of_pos_left a h
    rw [mul_add] at c
    exact lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left (Nat.cast_nonneg t) hk) _) c
  exact_mod_cast b

theorem enlargement (hk : 1 ≤ k) (hx : (u : ℝ) = k * x) (hy : (v : ℝ) = k * y) :
    (similar u v = true → similar x y = true) ∧
    (shrinks x y = true → shrinks u v = true) ∧
    (profile u v).registralReturn ≤ (profile x y).registralReturn ∧
    (profile u v).proximity ≤ (profile x y).proximity ∧
    (profile x y).closure ≤ (profile u v).closure := by
  have h : 0 < k := lt_of_lt_of_le zero_lt_one hk
  obtain ⟨xp, xn⟩ := scaled_sign h hx
  obtain ⟨yp, yn⟩ := scaled_sign h hy
  have gap := wider_gap hk hx hy (tolerance x y)
  have rev := wider_gap hk hy hx (tolerance x y)
  have sum := wider (u := u + v) (x := x + y) hk
    (by rw [Int.cast_add, Int.cast_add, mul_add, hx, hy])
  have second := wider hk hy
  have dir : direction u = direction v ↔ direction x = direction y := by
    simp only [direction, xp, xn, yp, yn]
  have tol : tolerance u v = tolerance x y := by simp only [tolerance, dir]
  simp only [profile, similar, shrinks, tol, dir, decide_eq_true_eq, xp, xn, yp, yn]
  split_ifs <;> omega

theorem ratio_three_halves :
    (6 : ℝ) = 3 / 2 * 4 ∧ (-3 : ℝ) = 3 / 2 * (-2) ∧
    profile 4 (-2) = ⟨some false, some true, 1, 4, 1⟩ ∧
    profile 6 (-3) = ⟨none, none, 0, 3, 2⟩ := by
  exact ⟨by norm_num, by norm_num, by decide, by decide⟩

end Musiclib.Expectation.Narmour
