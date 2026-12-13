import Math.Acoustics.Spectralism

noncomputable section
namespace Musiclib.Modern.Tape

abbrev Signal := ℤ → ℝ

def splice (d : ℤ) (x y : Signal) : Signal := fun t ↦ if t < d then x t else y (t - d)
def reverse (c : ℤ) (x : Signal) : Signal := fun t ↦ x (c - t)
def shift (d : ℤ) (x : Signal) : Signal := fun t ↦ x (t - d)
def grain (a b : ℤ) (w x : Signal) : Signal :=
  fun t ↦ if a ≤ t ∧ t < b then w (t - a) * x t else 0

theorem splice_assoc (d e : ℤ) (he : 0 ≤ e) (x y z : Signal) :
    splice (d + e) (splice d x y) z = splice d x (splice e y z) := by
  funext t
  unfold splice
  by_cases h : t < d
  · simp [h, show t < d + e by omega]
  by_cases k : t < d + e
  · simp [h, k, show t - d < e by omega]
  simp [h, k, show ¬ t - d < e by omega, sub_add_eq_sub_sub]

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

def impulse : Signal := fun t ↦ if t = 0 then 1 else 0

theorem grain_window :
    grain 0 2 impulse impulse 0 = 1 ∧ grain 0 2 impulse impulse 2 = 0 := by
  norm_num [grain, impulse]

theorem stretch_impulse {m : ℤ} (hm : 0 < m) : stretch m impulse = impulse := by
  funext t
  by_cases h : m ∣ t
  · obtain ⟨u, rfl⟩ := h
    simp [stretch, impulse, Int.mul_ediv_cancel_left _ hm.ne', hm.ne']
  have hn : t ≠ 0 := fun e ↦ h (e.symm ▸ dvd_zero m)
  simp [stretch, impulse, h, hn]

theorem commute_iff {m : ℤ} (hm : 0 < m) (d : ℤ) :
    (∀ x, stretch m (shift d x) = shift d (stretch m x)) ↔ m * d = d := by
  constructor
  · intro h
    have e := congrFun (h impulse) (m * d)
    rw [scaled hm, stretch_impulse hm] at e
    by_contra hn
    simp [shift, impulse, sub_ne_zero.mpr hn] at e
  · intro h x
    rw [scaled hm, h]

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

theorem stretch_loop {m : ℤ} (hm : 0 < m) (n : ℕ) (p : ℤ) (x : Signal) :
    stretch m (loop n p x) = loop n (m * p) (stretch m x) := by
  unfold loop
  rw [stretch_fir hm]
  have eq : (fun i : Fin n ↦ m * (i.val * p : ℤ)) = (fun i : Fin n ↦ i.val * (m * p)) := by
    funext i
    ring
  rw [eq]

theorem two_takes :
    loop 2 3 impulse 0 = 1 ∧ loop 2 3 impulse 3 = 1 ∧ loop 2 3 impulse 2 = 0 ∧
    ¬ ∀ x, stretch 2 (shift 3 x) = shift 3 (stretch 2 x) := by
  rw [commute_iff (by decide : (0 : ℤ) < 2)]
  simp only [loop, fir, Fin.sum_univ_two]
  norm_num [shift, impulse]

theorem old_delay_fails :
    stretch 2 (shift 3 impulse) 6 = 1 ∧
      shift 3 (stretch 2 impulse) 6 = 0 ∧ shift 3 (stretch 2 impulse) 3 = 1 := by
  have hm : (0 : ℤ) < 2 := by decide
  rw [scaled hm, stretch_impulse hm]
  norm_num [shift, impulse]

def gain (w x : Signal) : Signal := fun t ↦ w t * x t

theorem gain_linear (w x y : Signal) (c : ℝ) :
    gain w (fun t ↦ c * x t + y t) = fun t ↦ c * gain w x t + gain w y t := by
  funext t
  unfold gain
  ring

def dynamic (x : ℝ) := |x| * x

theorem nonlinear : dynamic (1 + 1) ≠ dynamic 1 + dynamic 1 := by norm_num [dynamic]

def selfGain (x : Signal) : Signal := gain (fun t ↦ |x t|) x

theorem signal_nonlinear : selfGain (impulse + impulse) ≠ selfGain impulse + selfGain impulse := by
  intro h
  have e := congrFun h 0
  norm_num [selfGain, gain, impulse] at e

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
