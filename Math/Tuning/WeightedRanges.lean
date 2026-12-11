import Math.Tuning.Commas

/-! # Certified weighted comparisons over whole ranges of octave divisions -/

namespace Musiclib.Math.Tuning

private structure Bounds where
  lo : ℚ
  hi : ℚ

private def f : Bounds := ⟨31/53, 117/200⟩
private def t : Bounds := ⟨47/146, 66/205⟩

private theorem enclosures : (f.lo : ℝ) ≤ fifth ∧ fifth ≤ (f.hi : ℝ) ∧
    (t.lo : ℝ) ≤ majorThird ∧ majorThird ≤ (t.hi : ℝ) := by
  have cmp (x y : ℝ) (m n : ℕ) (hx : 0 < x) (h : x^m < y^n) :
      (m : ℝ) * Real.logb 2 x < (n : ℝ) * Real.logb 2 y := by
    simpa only [Real.logb_pow] using Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hx m) h
  have a := pure_bounds.1
  have b := cmp (3/2) 2 200 117 (by norm_num) (by norm_num)
  have c := cmp 2 (5/4) 47 146 (by norm_num) (by norm_num)
  have d := cmp (5/4) 2 205 66 (by norm_num) (by norm_num)
  norm_num [Real.logb_self_eq_one] at b c d
  unfold fifth at a
  norm_num [f,t,fifth,majorThird]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def steps (b : Bounds) (n : ℕ) : ℤ := ⌊(n : ℚ) * b.lo + 1/2⌋
private def frac (b : Bounds) (n : ℕ) : ℚ := steps b n / (n : ℚ)
private def lower (b : Bounds) (n : ℕ) : ℚ := (max 0 (max (frac b n-b.hi) (b.lo-frac b n)))^2
private def upper (b : Bounds) (n : ℕ) : ℚ := (max (frac b n-b.lo) (b.hi-frac b n))^2
private def SameStep (b : Bounds) (n : ℕ) : Prop :=
  (steps b n : ℚ) ≤ n * b.lo + 1/2 ∧ n*b.hi + 1/2 < steps b n + 1
private instance (b : Bounds) (n : ℕ) : Decidable (SameStep b n) := inferInstanceAs (Decidable (_ ∧ _))

private theorem error_bounds {b : Bounds} {n : ℕ} {x : ℝ} (lo : (b.lo : ℝ) ≤ x)
    (hi : x ≤ (b.hi : ℝ)) (same : SameStep b n) :
    (lower b n : ℝ) ≤ squaredError n x ∧ squaredError n x ≤ (upper b n : ℝ) := by
  have sl := (Rat.cast_le (K := ℝ)).2 same.1
  have su := (Rat.cast_lt (K := ℝ)).2 same.2
  push_cast at sl su
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have s : nearest n x = steps b n := Int.floor_eq_iff.mpr
    ⟨by linarith [mul_le_mul_of_nonneg_left lo nn], by linarith [mul_le_mul_of_nonneg_left hi nn]⟩
  let q := (frac b n : ℝ)
  have err : squaredError n x = |q-x|^2 := by simp [squaredError, s, q, frac]
  rw [err]
  unfold lower upper
  push_cast
  change (max 0 (max (q - _) (_ - q)))^2 ≤ _ ∧ _ ≤ (max (q - _) (_ - q))^2
  have h₁ : max 0 (max (q-b.hi) (b.lo-q)) ≤ |q-x| := by
    rw [max_le_iff, max_le_iff]
    exact ⟨abs_nonneg _, (sub_le_sub_left hi _).trans (le_abs_self _),
      by linarith [neg_le_abs (q-x)]⟩
  have h₂ : |q-x| ≤ max (q-b.lo) (b.hi-q) := by
    rw [abs_le]
    constructor <;> linarith [le_max_left (q-b.lo) (b.hi-q), le_max_right (q-b.lo) (b.hi-q)]
  exact ⟨pow_le_pow_left₀ (le_max_left ..) h₁ 2, pow_le_pow_left₀ (abs_nonneg _) h₂ 2⟩

private def Gap (target n : ℕ) (w : ℚ) : Prop :=
  upper f target + w * upper t target < lower f n + w * lower t n
private instance (target n : ℕ) (w : ℚ) : Decidable (Gap target n w) := inferInstanceAs (Decidable (_ < _))

private theorem table : ∀ j : Fin 53, let n := j.val + 1
    (SameStep f n ∧ SameStep t n) ∧
    (n < 12 → Gap 12 n 0 ∧ Gap 12 n 10) ∧
    (n < 31 → Gap 31 n (1/4) ∧ Gap 31 n 100) ∧
    (n < 53 → Gap 53 n 0 ∧ Gap 53 n 10) := by decide +kernel

private theorem step_pair (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 53) : SameStep f n ∧ SameStep t n := by
  simpa [Nat.sub_add_cancel hn] using (table ⟨n-1, by omega⟩).1

private theorem gap_at {k n : ℕ} {w : ℚ} (hk : 1 ≤ k) (hk' : k ≤ 53) (hn : 1 ≤ n)
    (hn' : n ≤ 53) (hw : 0 ≤ w) (h : Gap k n w) : energy 1 w k < energy 1 w n := by
  obtain ⟨fl,fu,tl,tu⟩ := enclosures
  obtain ⟨_,kf⟩ := error_bounds fl fu (step_pair k hk hk').1
  obtain ⟨_,kt⟩ := error_bounds tl tu (step_pair k hk hk').2
  obtain ⟨nf,_⟩ := error_bounds fl fu (step_pair n hn hn').1
  obtain ⟨nt,_⟩ := error_bounds tl tu (step_pair n hn hn').2
  have gap : (upper f k : ℝ) + w * (upper t k : ℝ) < lower f n + w * (lower t n : ℝ) := by exact_mod_cast h
  have pos : (0 : ℝ) ≤ w := by exact_mod_cast hw
  unfold energy
  linarith [mul_le_mul_of_nonneg_left kt pos, mul_le_mul_of_nonneg_left nt pos]

private theorem interpolate {k n : ℕ} {lo hi w : ℝ} (a : energy 1 lo k < energy 1 lo n)
    (b : energy 1 hi k < energy 1 hi n) (hl : lo ≤ w) (hu : w ≤ hi) : energy 1 w k < energy 1 w n := by
  unfold energy at *
  by_cases ht : squaredError k majorThird ≤ squaredError n majorThird
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (le_of_not_ge ht))]

/-- Fifth weight is normalized to one. The third weight can vary continuously on each interval. -/
theorem weighted_ranges (n : ℕ) (hn : 1 ≤ n) (w : ℝ) :
    (n < 12 → 0 ≤ w → w ≤ 10 → energy 1 w 12 < energy 1 w n) ∧
    (n < 31 → 1/4 ≤ w → w ≤ 100 → energy 1 w 31 < energy 1 w n) ∧
    (n < 53 → 0 ≤ w → w ≤ 10 → energy 1 w 53 < energy 1 w n) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h hl hu
  all_goals have row := (table ⟨n-1, by omega⟩).2
  all_goals simp only [Nat.sub_add_cancel hn] at row
  · obtain ⟨a,b⟩ := row.1 h
    exact interpolate (by simpa using gap_at (by decide) (by decide) hn (by omega) (by decide) a)
      (by norm_num at *; exact_mod_cast gap_at (by decide) (by decide) hn (by omega) (by decide) b) hl hu
  · obtain ⟨a,b⟩ := row.2.1 h
    exact interpolate (by simpa using gap_at (by decide) (by decide) hn (by omega) (by norm_num) a)
      (by exact_mod_cast gap_at (by decide) (by decide) hn (by omega) (by decide) b) hl hu
  · obtain ⟨a,b⟩ := row.2.2 h
    exact interpolate (by simpa using gap_at (by decide) (by decide) hn (by omega) (by decide) a)
      (by exact_mod_cast gap_at (by decide) (by decide) hn (by omega) (by decide) b) hl hu

/-- Scaling both weights by any positive fifth weight preserves every strict comparison. -/
theorem energy_scale_iff (u w : ℝ) (hu : 0 < u) (n m : ℕ) :
    energy u (u*w) n < energy u (u*w) m ↔ energy 1 w n < energy 1 w m := by
  have scale (k : ℕ) : energy u (u*w) k = u * energy 1 w k := by unfold energy; ring
  rw [scale n, scale m, mul_lt_mul_iff_right₀ hu]

/-- Doubling the 12-EDO grid gives exactly the same two approximants and hence ties at all weights. -/
theorem energy24_eq12 (u v : ℝ) : energy u v 24 = energy u v 12 := by
  obtain ⟨fl,fu,tl,tu⟩ := pure_bounds
  have a : nearest 12 fifth = 7 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have b : nearest 24 fifth = 14 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have c : nearest 12 majorThird = 4 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have d : nearest 24 majorThird = 8 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  norm_num [energy, squaredError, a, b, c, d]

end Musiclib.Math.Tuning
