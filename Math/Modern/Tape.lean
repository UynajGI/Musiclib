import Math.Acoustics.Spectralism

noncomputable section
namespace Musiclib.Modern.Tape

abbrev Signal := ℤ → ℝ

def splice (d : ℤ) (x y : Signal) : Signal := fun t ↦ if t < d then x t else y (t - d)
def reverse (c : ℤ) (x : Signal) : Signal := fun t ↦ x (c - t)
def shift (d : ℤ) (x : Signal) : Signal := fun t ↦ x (t - d)
def grain (a b : ℤ) (w x : Signal) : Signal :=
  fun t ↦ if a ≤ t ∧ t < b then w (t - a) * x t else 0

theorem outside (a b t : ℤ) (w x : Signal) (h : t < a ∨ b ≤ t) : grain a b w x t = 0 :=
  if_neg (by omega)

theorem rewind (c : ℤ) (x : Signal) : reverse c (reverse c x) = x := by
  funext t
  simp [reverse]

def stretch (m : ℤ) (x : Signal) : Signal := fun t ↦ if m ∣ t then x (t / m) else 0

theorem scaled {m : ℤ} (hm : 0 < m) (d : ℤ) (x : Signal) :
    stretch m (shift d x) = shift (m * d) (stretch m x) := by
  funext t
  unfold shift stretch
  by_cases h : m ∣ t
  · obtain ⟨u, rfl⟩ := h
    rw [← mul_sub]
    simp [Int.mul_ediv_cancel_left _ hm.ne']
  · have k : ¬ m ∣ t - m * d := by
      intro e
      exact h (by simpa using dvd_add e (dvd_mul_right m d))
    simp [h, k]

variable {ι : Type*} [Fintype ι]

def fir (d : ι → ℤ) (a : ι → ℝ) (x : Signal) : Signal :=
  fun t ↦ ∑ i, a i * shift (d i) x t

def loop (n : ℕ) (period : ℤ) (x : Signal) :=
  fir (fun i : Fin n ↦ (i.val : ℤ) * period) (fun _ ↦ 1) x

theorem shift_fir (d : ι → ℤ) (a : ι → ℝ) (x : Signal) (s : ℤ) :
    shift s (fir d a x) = fir d a (shift s x) := by
  funext t
  simp only [shift, fir, sub_right_comm t s]

theorem stretch_fir {m : ℤ} (hm : 0 < m) (d : ι → ℤ) (a : ι → ℝ) (x : Signal) :
    stretch m (fir d a x) = fir (fun i ↦ m * d i) a (stretch m x) := by
  funext t
  simp only [fir, ← scaled hm]
  by_cases h : m ∣ t <;> simp [stretch, h, fir]

theorem causal_fir (d : ι → ℤ) (a : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (x y : Signal) (t : ℤ) (h : ∀ u ≤ t, x u = y u) : fir d a x t = fir d a y t := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (a i * ·) (h _ (sub_le_self t (hd i)))

def dynamic (x : ℝ) := |x| * x

theorem nonlinear : dynamic (1 + 1) ≠ dynamic 1 + dynamic 1 := by norm_num [dynamic]

theorem singular : ¬ ∃ y : ℝ, y = 1 + 1 * y := by
  rintro ⟨y, h⟩
  linarith

def echo {d : ℕ} (hd : 0 < d) (a : ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  if h : d ≤ t then x t + a * echo hd a x (t - d) else x t
termination_by t
decreasing_by omega

variable {d : ℕ} (hd : 0 < d) (a : ℝ)

private theorem echo_step (x : ℕ → ℝ) (t : ℕ) :
    echo hd a x t = (if d ≤ t then x t + a * echo hd a x (t - d) else x t) := by
  rw [echo]
  split <;> rfl

include hd in
theorem causal (x y : ℕ → ℝ) (t : ℕ) (h : ∀ u ≤ t, x u = y u) :
    echo hd a x t = echo hd a y t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [echo_step hd a x t, echo_step hd a y t, h t le_rfl]
    split
    · rw [ih (t - d) (by omega) (fun u hu ↦ h u (by omega))]
    · rfl

include hd in
theorem linear (x y : ℕ → ℝ) (c : ℝ) (t : ℕ) :
    echo hd a (fun u ↦ c * x u + y u) t = c * echo hd a x t + echo hd a y t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [echo_step hd a _ t, echo_step hd a x t, echo_step hd a y t]
    split
    · rw [ih (t - d) (by omega)]
      ring
    · rfl

include hd in
theorem stable (ha : |a| < 1) (x : ℕ → ℝ) (M : ℝ) (hx : ∀ u, |x u| ≤ M) (t : ℕ) :
    |echo hd a x t| ≤ M / (1 - |a|) := by
  have h := sub_pos.mpr ha
  have e := div_mul_cancel₀ M h.ne'
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [echo]
    split
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith [hx t, mul_le_mul_of_nonneg_left (ih (t - d) (by omega)) (abs_nonneg a)]
    · have p := (abs_nonneg (x t)).trans (hx t)
      linarith [hx t, mul_nonneg (abs_nonneg a) (div_nonneg p h.le)]

end Musiclib.Modern.Tape
