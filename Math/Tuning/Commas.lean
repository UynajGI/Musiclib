import Math.Tuning.EqualTemperament
import Mathlib.Algebra.Field.ZMod

/-! # Five-limit commas and the one-third-comma fifth of 19 EDO -/

namespace Musiclib.Math.Tuning

private def exponents (a b c : ℤ) : Multiplicative (PrimeIndex 5 → ℤ) :=
  Multiplicative.ofAdd fun i => if i.val.val = 2 then a else if i.val.val = 3 then b else c

theorem commas_in_fiveLimit : pythagoreanComma ∈ justGroup 5 ∧ syntonicComma ∈ justGroup 5 ∧
    schisma ∈ justGroup 5 := by
  have hp : pythagoreanComma ∈ justGroup 5 := ⟨exponents (-19) 12 0, by decide +kernel⟩
  have hs : syntonicComma ∈ justGroup 5 := ⟨exponents (-4) 4 (-1), by decide +kernel⟩
  exact ⟨hp, hs, (justGroup 5).div_mem hp hs⟩

theorem commas_nontrivial : pythagoreanComma ≠ 1 ∧ syntonicComma ≠ 1 ∧ schisma ≠ 1 := by decide +kernel

noncomputable def ratioCents (r : Ratio) : ℝ :=
  Core.Frequency.cents ⟨(r.val : ℝ), by exact_mod_cast r.property⟩

private theorem log_pow_lt (x y : ℝ) (m n : ℕ) (hx : 0 < x) (h : x ^ m < y ^ n) :
    (m : ℝ) * Real.logb 2 x < (n : ℝ) * Real.logb 2 y := by
  simpa only [Real.logb_pow] using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hx m) h

/-- Rational powers separate the Pythagorean comma (23–24 cents), syntonic comma (21–22)
and schisma (1–2). All bounds are strict. -/
theorem comma_cent_bounds : 23 < ratioCents pythagoreanComma ∧ ratioCents pythagoreanComma < 24 ∧
    21 < ratioCents syntonicComma ∧ ratioCents syntonicComma < 22 ∧
    1 < ratioCents schisma ∧ ratioCents schisma < 2 := by
  obtain ⟨hp, hs, hk⟩ := comma_ratios
  have pl := log_pow_lt 2 (531441/524288) 1 52 (by norm_num) (by norm_num)
  have pu := log_pow_lt (531441/524288) 2 50 1 (by norm_num) (by norm_num)
  have sl := log_pow_lt 2 (81/80) 1 56 (by norm_num) (by norm_num)
  have su := log_pow_lt (81/80) 2 55 1 (by norm_num) (by norm_num)
  have kl := log_pow_lt 2 (32805/32768) 1 800 (by norm_num)
    (by rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast (show 2^1 * 32768^800 < 32805^800 by decide +kernel))
  have ku := log_pow_lt (32805/32768) 2 600 1 (by norm_num)
    (by rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast (show 32805^600 < 2^1 * 32768^600 by decide +kernel))
  norm_num [Real.logb_self_eq_one] at pl pu sl su kl ku
  norm_num [ratioCents, Core.Frequency.cents, hp, hs, hk]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

noncomputable def thirdCommaFifth : ℝ := fifth - Real.logb 2 (81 / 80) / 3

private theorem target_tripled : 3 * thirdCommaFifth = Real.logb 2 (10/3) := by
  rw [show (10/3 : ℝ) = (3/2)^3 / (81/80) by norm_num,
    Real.logb_div (by norm_num) (by norm_num), Real.logb_pow]
  unfold thirdCommaFifth fifth
  ring

/-- The 11-step fifth is flat of the one-third-comma meantone fifth by less than a tenth of a cent. -/
theorem thirdCommaFifth19_bounds : 0 < 1200 * (thirdCommaFifth - 11/19) ∧
    1200 * (thirdCommaFifth - 11/19) < 1/10 := by
  have lo := log_pow_lt 2 (10/3) 33 19 (by norm_num) (by norm_num)
  have hi := log_pow_lt (10/3) 2 213 370 (by norm_num)
    (by rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast (show 10^213 < 2^370 * 3^213 by decide +kernel))
  norm_num [Real.logb_self_eq_one, ← target_tripled] at lo hi
  constructor <;> linarith

/-- Following fifths in 19 EDO returns to its starting class exactly at multiples of 19. -/
theorem fifthCycle19 (k : ℤ) : (11 * (k : ZMod 19) = 0) ↔ 19 ∣ k := by
  rw [← show ((11*k : ℤ) : ZMod 19) = 11 * (k : ZMod 19) by push_cast; rfl,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (19 : ℤ) ∣ 11*k ↔ 19 ∣ k
  omega

end Musiclib.Math.Tuning
