import Math.Global.ZhuMeasure

namespace Musiclib.Global.Chinese.ZhuCents
open ZhuMeasure

def octaves : Register → ℕ
  | .doubled => 0
  | .regular => 1
  | .half => 2

noncomputable def reading (t : Table) (k : Register) : ℝ := digits t k / (scale t : ℝ)

theorem frequency_ratio {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    (c / y) / (c / x) = x / y := by field_simp

theorem exact_register (k : Register) :
    centValue (semitone / divisor k) = 100 - 1200 * octaves k := by
  have hr : 0 < semitone := Real.rpow_pos_of_pos (by norm_num) _
  have hd : (divisor k : ℝ) = 2 ^ octaves k := by cases k <;> norm_num [divisor, octaves]
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hd, ← semitone_cents, centValue, centValue, Real.log_div hr.ne.symm (by positivity),
    Real.log_pow]
  field_simp

theorem table_cents (t : Table) (k : Register) (n : ℕ) (hn : 0 < n) :
    0 < centValue ((reading t k)⁻¹ ^ n) - n * (1200 * (octaves k : ℝ) - 100) ∧
    centValue ((reading t k)⁻¹ ^ n) - n * (1200 * (octaves k : ℝ) - 100) ≤
      n * (1200 * (1 / (digits t k : ℝ)) / Real.log 2) := by
  have hu : 0 < (scale t : ℝ) := by cases t <;> norm_num [scale]
  have hm : 0 < (digits t k : ℝ) := by cases t <;> cases k <;> norm_num [digits]
  have ha : 0 < reading t k := div_pos hm hu
  have p := precision t k
  have h := cent_truncation ha (sub_pos.mp p.1) p.2.le n hn
  have unit : 1 / (scale t : ℝ) / reading t k = 1 / (digits t k : ℝ) := by
    unfold reading
    field_simp
  have eq : centValue ((reading t k)⁻¹ ^ n) = -(n * centValue (reading t k)) := by
    rw [centValue, centValue, Real.log_pow, Real.log_inv]
    ring
  rw [cent_drift, exact_register, unit] at h
  rw [eq, show -((n : ℝ) * centValue (reading t k)) - n * (1200 * (octaves k : ℝ) - 100) =
    n * (100 - 1200 * (octaves k : ℝ) - centValue (reading t k)) by ring]
  exact h

noncomputable def loss (u : ℕ) (q : ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, q⁻¹ ^ i) / (u : ℝ)

theorem positive {u n : ℕ} {x q : ℝ} (hu : 0 < u) (hx : 0 < x) (hq : 0 < q)
    (h : loss u q n < x / q ^ n) : 0 < successive u q x n := by
  linarith only [((geometric_loss hu hq hx.le n).2.trans_lt h)]

theorem step_cents {u n : ℕ} {x q : ℝ} (hu : 0 < u) (hx : 0 < x) (hq : 0 < q)
    (hl : 0 < successive u q x n) :
    0 ≤ centValue (x / successive u q x n) - centValue (q ^ n) ∧
    centValue (x / successive u q x n) - centValue (q ^ n) ≤
      1200 * (loss u q n / successive u q x n) / Real.log 2 := by
  have hf := pow_pos hq n
  have eq : centValue (x / successive u q x n) - centValue (q ^ n) =
      centValue (x / q ^ n) - centValue (successive u q x n) := by
    simp only [centValue, Real.log_div hx.ne.symm hl.ne.symm, Real.log_div hx.ne.symm hf.ne.symm]
    ring
  rw [eq]
  have h := geometric_loss hu hq hx.le n
  rcases (sub_nonneg.mp h.1).eq_or_lt with e | e
  · have hz : 0 ≤ loss u q n := h.1.trans h.2
    rw [e, sub_self]
    exact ⟨le_rfl, by positivity⟩
  have b := cent_truncation hl e h.2 1 (by decide)
  simp only [pow_one, Nat.cast_one, one_mul] at b
  exact ⟨b.1.le, b.2⟩

theorem zhu_cents {u n : ℕ} {x : ℝ} (hu : 0 < u) (hx : 0 < x) (hn : 0 < n)
    (hl : 0 < successive u zhu25 x n) :
    -(n * (1200 * (1 / 10 ^ 24 / (zhu25 : ℝ)) / Real.log 2)) ≤
      centValue (x / successive u zhu25 x n) - n * 100 ∧
    centValue (x / successive u zhu25 x n) - n * 100 <
      1200 * (loss u zhu25 n / successive u zhu25 x n) / Real.log 2 := by
  have a := step_cents hu hx (by norm_num [zhu25] : 0 < (zhu25 : ℝ)) hl
  have b := zhu25_cents n hn
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

theorem collapsed : successive 1 zhu25 1 1 = 0 := by
  have hf : ⌊1 / (zhu25 : ℝ)⌋₊ = 0 := by
    have hq : 0 < (zhu25 : ℝ) := by norm_num [zhu25]
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num [zhu25]
  simp only [successive, down, Nat.cast_one, mul_one, hf, Nat.cast_zero, div_one]

end Musiclib.Global.Chinese.ZhuCents
