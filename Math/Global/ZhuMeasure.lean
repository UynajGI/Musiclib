import Math.Global.Lu

namespace Musiclib.Global.Chinese.ZhuMeasure

inductive Register where
  | doubled | regular | half

inductive Table where
  | accumulation | length

def divisor : Register → ℕ
  | .doubled => 1
  | .regular => 2
  | .half => 4

def scale : Table → ℕ
  | .accumulation => 10 ^ 24
  | .length => 10 ^ 17

def digits : Table → Register → ℕ
  | .accumulation, .doubled => 1059463094359295264561825
  | .accumulation, .regular => 529731547179647632280912
  | .accumulation, .half => 264865773589823816140456
  | .length, .doubled => 105946309435929526
  | .length, .regular => 52973154717964763
  | .length, .half => 26486577358982381

theorem units :
    scale .accumulation = (10 ^ 8) ^ 3 ∧ scale .length = 10 * (10 ^ 8) ^ 2 ∧
    scale .accumulation = 10 ^ 7 * scale .length ∧
    (digits .accumulation .doubled : ℚ) / scale .accumulation = zhu25 := by
  norm_num [scale, digits, zhu25]

theorem weights (k : Register) :
    digits .accumulation k = digits .accumulation .doubled / divisor k ∧
    digits .length k = digits .accumulation .doubled / (divisor k * 10 ^ 7) ∧
    digits .length k = digits .accumulation k / 10 ^ 7 := by
  cases k <;> decide +kernel

theorem precision (t : Table) (k : Register) :
    0 < semitone / divisor k - digits t k / (scale t : ℝ) ∧
    semitone / divisor k - digits t k / (scale t : ℝ) < 1 / (scale t : ℝ) := by
  have h := zhu25_bound
  norm_num [zhu25] at h
  cases t <;> cases k <;> norm_num [scale, digits, divisor] <;> constructor <;> linarith

theorem exact_floor (t : Table) (k : Register) :
    ⌊semitone / divisor k * scale t⌋₊ = digits t k := by
  have hs : 0 < (scale t : ℝ) := by cases t <;> norm_num [scale]
  have hr : 0 ≤ semitone := Real.rpow_nonneg (by norm_num) _
  obtain ⟨hl, hu⟩ := precision t k
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨((div_lt_iff₀ hs).mp (sub_pos.mp hl)).le, ?_⟩
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hs] at hu
  rwa [add_comm] at hu

noncomputable def down (u : ℕ) (x : ℝ) : ℝ := ⌊x * u⌋₊ / (u : ℝ)

noncomputable def successive (u : ℕ) (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => down u (successive u q x n / q)

theorem step_error {u : ℕ} {x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    0 ≤ x - down u x ∧ x - down u x < 1 / (u : ℝ) := by
  have hp : 0 < (u : ℝ) := by exact_mod_cast hu
  unfold down
  rw [sub_nonneg, div_le_iff₀ hp, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp, add_comm]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem geometric_loss {u : ℕ} {q x : ℝ} (hu : 0 < u) (hq : 0 < q) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ x / q ^ n - successive u q x n ∧
    x / q ^ n - successive u q x n ≤ (∑ i ∈ Finset.range n, q⁻¹ ^ i) / (u : ℝ) := by
  induction n with
  | zero => simp [successive]
  | succ n ih =>
    have hp : 0 ≤ successive u q x n := by
      cases n with
      | zero => exact hx
      | succ m => simp only [successive, down]; positivity
    have hs := step_error hu (div_nonneg hp hq.le)
    rw [successive, pow_succ, geom_sum_succ]
    have lo := div_nonneg ih.1 hq.le
    have hi := div_le_div_of_nonneg_right ih.2 hq.le
    simp only [div_eq_mul_inv, mul_inv] at hs lo hi ⊢
    constructor <;> linarith only [lo, hi, hs.1, hs.2]

theorem divisor_error {q r ε x : ℝ} (hq : 0 < q) (hr : q ≤ r)
    (he : r - q ≤ ε) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ x / q ^ n - x / r ^ n ∧ x / q ^ n - x / r ^ n ≤ x * n * ε / (r * q ^ n) := by
  have hp := hq.trans_le hr
  have hδ : q⁻¹ - r⁻¹ ≤ ε / (r * q) := by
    calc
      _ = (r - q) / (r * q) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)
  cases n with
  | zero => simp
  | succ n =>
    have h := truncation (inv_pos.mpr hp).le ((inv_le_inv₀ hp hq).mpr hr) hδ n
    rw [div_eq_mul_inv x, div_eq_mul_inv x, ← mul_sub, ← inv_pow, ← inv_pow]
    refine ⟨mul_nonneg hx h.1, (mul_le_mul_of_nonneg_left h.2 hx).trans_eq ?_⟩
    push_cast
    rw [inv_pow, pow_succ]
    field_simp

theorem total_error {u : ℕ} {q r ε x : ℝ} (hu : 0 < u) (hq : 0 < q) (hr : q ≤ r)
    (he : r - q ≤ ε) (hx : 0 ≤ x) (n : ℕ) :
    -((∑ i ∈ Finset.range n, q⁻¹ ^ i) / (u : ℝ)) ≤ successive u q x n - x / r ^ n ∧
    successive u q x n - x / r ^ n ≤ x * n * ε / (r * q ^ n) := by
  have a := geometric_loss hu hq hx n
  have b := divisor_error hq hr he hx n
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

theorem zhu_error {u : ℕ} {x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (n : ℕ) :
    -((∑ i ∈ Finset.range n, (zhu25 : ℝ)⁻¹ ^ i) / (u : ℝ)) ≤
      successive u zhu25 x n - x / semitone ^ n ∧
    successive u zhu25 x n - x / semitone ^ n ≤
      x * n * (1 / 10 ^ 24) / (semitone * (zhu25 : ℝ) ^ n) :=
  total_error hu (by norm_num [zhu25] : 0 < (zhu25 : ℝ)) (sub_pos.mp zhu25_bound.1).le
    zhu25_bound.2.le hx n

theorem repeated_or_final :
    successive 10 zhu25 2 2 = 16 / 10 ∧ down 10 (2 / (zhu25 : ℝ) ^ 2) = 17 / 10 := by
  have hq : 0 < (zhu25 : ℝ) := by norm_num [zhu25]
  have h₁ : ⌊2 / (zhu25 : ℝ) * 10⌋₊ = 18 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num [zhu25]
  have h₂ : ⌊18 / 10 / (zhu25 : ℝ) * 10⌋₊ = 16 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num [zhu25]
  have h₃ : ⌊2 / (zhu25 : ℝ) ^ 2 * 10⌋₊ = 17 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num [zhu25]
  simp only [successive, down, Nat.cast_ofNat, h₁, h₂, h₃, and_self]

end Musiclib.Global.Chinese.ZhuMeasure
