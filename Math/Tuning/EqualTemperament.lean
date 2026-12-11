import Core.Frequency
import Math.Tuning.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Nearest-step equal temperaments, continued fractions and meantone -/

namespace Musiclib.Math.Tuning

noncomputable def fifth := Real.logb 2 (3 / 2)
noncomputable def majorThird := Real.logb 2 (5 / 4)

private theorem log_compare (x y : ℝ) (m n : ℕ) (hx : 0 < x) (h : x ^ m < y ^ n) :
    (m : ℝ) * Real.logb 2 x < (n : ℝ) * Real.logb 2 y := by
  simpa only [Real.logb_pow] using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hx m) h

/-- Rational enclosures certified by comparing integer powers of the underlying frequency ratios. -/
theorem pure_bounds : 31 / 53 < fifth ∧ fifth < 86 / 147 ∧
    9 / 28 < majorThird ∧ majorThird < 19 / 59 := by
  have a := log_compare 2 (3/2) 31 53 (by norm_num) (by norm_num)
  have b := log_compare (3/2) 2 147 86 (by norm_num) (by norm_num)
  have c := log_compare 2 (5/4) 9 28 (by norm_num) (by norm_num)
  have d := log_compare (5/4) 2 59 19 (by norm_num) (by norm_num)
  norm_num [Real.logb_self_eq_one] at a b c d
  unfold fifth majorThird
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Nearest step in an `n`-division octave, with upward ties. -/
noncomputable def nearest (n : ℕ) (x : ℝ) : ℤ := ⌊(n : ℝ) * x + 1 / 2⌋

noncomputable def squaredError (n : ℕ) (x : ℝ) : ℝ := ((nearest n x : ℝ) / n - x) ^ 2
noncomputable def energy (w₃ w₅ : ℝ) (n : ℕ) : ℝ := w₃ * squaredError n fifth + w₅ * squaredError n majorThird

def LocalMinimum (E : ℕ → ℝ) (n : ℕ) := E n < E (n-1) ∧ E n < E (n+1)

private theorem compareSteps {x : ℝ} {n m : ℕ} (a b : ℤ)
    (ha : (a : ℝ) ≤ n*x + 1/2 ∧ n*x + 1/2 < a+1)
    (hb : (b : ℝ) ≤ m*x + 1/2 ∧ m*x + 1/2 < b+1)
    (h : ((a : ℝ)/n-x)^2 < ((b : ℝ)/m-x)^2) : squaredError n x < squaredError m x := by
  simpa only [squaredError, nearest, Int.floor_eq_iff.mpr ha, Int.floor_eq_iff.mpr hb] using h

private theorem energy_lt {n m : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u ∨ 0 < v)
    (hf : squaredError n fifth < squaredError m fifth)
    (ht : squaredError n majorThird < squaredError m majorThird) : energy u v n < energy u v m := by
  unfold energy
  obtain h | h := hw
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf h) (mul_le_mul_of_nonneg_left ht.le hv)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hf.le hu) (mul_lt_mul_of_pos_left ht h)

/-- Both components improve strictly against both adjacent EDOs, for any nonnegative weights
with at least one positive weight. The error unit is octaves. -/
theorem adjacentMinima (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 < u ∨ 0 < v) :
    LocalMinimum (energy u v) 12 ∧ LocalMinimum (energy u v) 31 ∧ LocalMinimum (energy u v) 53 := by
  obtain ⟨fl, fu, tl, tu⟩ := pure_bounds
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply energy_lt hu hv hw
  next => apply compareSteps 7 6 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 4 4 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 7 8 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 4 4 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 18 18 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 10 10 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 18 19 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 10 10 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 31 30 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 17 17 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 31 32 <;> norm_num <;> (try constructor) <;> nlinarith
  next => apply compareSteps 17 17 <;> norm_num <;> (try constructor) <;> nlinarith

/-- The fifths of 12 and 53 EDO, and two bounding approximants of the pure major third,
are continued-fraction convergents. The mediant of 1/3 and 9/28 gives 31 EDO's 10/31. -/
theorem intervalConvergents :
    (∃ i, (7/12 : ℚ) = fifth.convergent i) ∧ (∃ i, (31/53 : ℚ) = fifth.convergent i) ∧
    (∃ i, (1/3 : ℚ) = majorThird.convergent i) ∧ (∃ i, (9/28 : ℚ) = majorThird.convergent i) := by
  obtain ⟨fl, fu, tl, tu⟩ := pure_bounds
  have d12 : (7/12 : ℚ).den = 12 := by decide +kernel
  have d53 : (31/53 : ℚ).den = 53 := by decide +kernel
  have d3 : (1/3 : ℚ).den = 3 := by decide +kernel
  have d28 : (9/28 : ℚ).den = 28 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Real.exists_rat_eq_convergent <;> rw [abs_lt] <;>
    norm_num [d12, d53, d3, d28] <;> constructor <;> linarith

/-- The mediant uses the reduced numerators and denominators of both rationals. -/
def mediant (a b : ℚ) : ℚ := (a.num + b.num : ℚ) / (a.den + b.den : ℚ)

/-- The 31-EDO major third is the mediant of two consecutive convergents of the pure third. -/
theorem third31_mediant : majorThird.convergent 1 = 1/3 ∧ majorThird.convergent 2 = 9/28 ∧
    nearest 31 majorThird = 10 ∧ (nearest 31 majorThird : ℚ)/31 =
      mediant (majorThird.convergent 1) (majorThird.convergent 2) := by
  obtain ⟨_, _, lo, hi⟩ := pure_bounds
  have pos : 0 < majorThird := by linarith
  have ylo : 59/19 < majorThird⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ pos]; linarith
  have yhi : majorThird⁻¹ < 28/9 := by rw [inv_eq_one_div, div_lt_iff₀ pos]; linarith
  have pos' : 0 < majorThird⁻¹ - 3 := by linarith
  have zlo : 9 < (majorThird⁻¹ - 3)⁻¹ := by rw [inv_eq_one_div, lt_div_iff₀ pos']; linarith
  have zhi : (majorThird⁻¹ - 3)⁻¹ < 10 := by rw [inv_eq_one_div, div_lt_iff₀ pos']; linarith
  have f₀ : ⌊majorThird⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have f₁ : ⌊majorThird⁻¹⌋ = 3 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have f₂ : ⌊(majorThird⁻¹-3)⁻¹⌋ = 9 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have c₁ : majorThird.convergent 1 = 1/3 := by norm_num [Real.convergent, Int.fract, f₀, f₁]
  have c₂ : majorThird.convergent 2 = 9/28 := by norm_num [Real.convergent, Int.fract, f₀, f₁, f₂]
  have step : nearest 31 majorThird = 10 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨c₁, c₂, step, ?_⟩
  rw [step, c₁, c₂]; decide +kernel

/-- The 5-limit patent val of 19 EDO assigns steps 19, 30 and 44 to primes 2, 3 and 5. -/
def meantone19 (x : Ratio) : ℤ := 19 * padicValRat 2 x.val + 30 * padicValRat 3 x.val + 44 * padicValRat 5 x.val

theorem meantone19_mul (x y : Ratio) : meantone19 (x*y) = meantone19 x + meantone19 y := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have xy : (x*y).val = x.val*y.val := rfl
  simp only [meantone19, xy, padicValRat.mul x.property.ne' y.property.ne']; ring

/-- Four 19-EDO fifths agree with two octaves and its major third. The actual syntonic
comma lies in the kernel of the prime valuation map. -/
theorem meantone19_syntonic : nearest 19 fifth = 11 ∧ nearest 19 majorThird = 6 ∧
    4 * (11 : ℤ) - 2 * 19 = 6 ∧ meantone19 syntonicComma = 0 := by
  obtain ⟨fl, fu, tl, tu⟩ := pure_bounds
  refine ⟨Int.floor_eq_iff.mpr ⟨?_, ?_⟩, Int.floor_eq_iff.mpr ⟨?_, ?_⟩, by decide, ?_⟩
  all_goals first | (norm_num; linarith) | decide +kernel

end Musiclib.Math.Tuning
