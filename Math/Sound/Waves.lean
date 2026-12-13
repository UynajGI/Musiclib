import Math.Sound.Modes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open Real
namespace Musiclib.Sound.Waves

def tone (k phase x : ℝ) := sin (k * x + phase)

def second (f : ℝ → ℝ) := deriv (deriv f)

theorem linear_arg (k phase x : ℝ) : HasDerivAt (fun y ↦ k * y + phase) k x := by
  simpa only [mul_one] using ((hasDerivAt_id' x).const_mul k).add_const phase

theorem tone_deriv (k phase x : ℝ) : deriv (tone k phase) x = cos (k * x + phase) * k :=
  (linear_arg k phase x).sin.deriv

theorem scaled_second (a k phase x : ℝ) :
    second (fun y ↦ a * tone k phase y) x = (-k ^ 2 * a) * tone k phase x := by
  have hd : deriv (fun y ↦ a * tone k phase y) = fun y ↦ a * (cos (k * y + phase) * k) :=
    funext fun y ↦ ((linear_arg k phase y).sin.const_mul a).deriv
  rw [second, hd, (((linear_arg k phase x).cos.mul_const k).const_mul a).deriv, tone]
  ring

def motion (k phase ω θ x t : ℝ) := tone k phase x * tone ω θ t

def Equation (c B : ℝ) (u : ℝ → ℝ → ℝ) := ∀ x t,
  second (u x) t = c ^ 2 * second (fun y ↦ u y t) x - B * second (second (fun y ↦ u y t)) x

theorem mode_equation (c B k phase ω θ : ℝ) (h : ω ^ 2 = c ^ 2 * k ^ 2 + B * k ^ 4) :
    Equation c B (motion k phase ω θ) := by
  intro x t
  have space : second (fun y ↦ motion k phase ω θ y t) =
      fun y ↦ (-k ^ 2 * tone ω θ t) * tone k phase y := by
    rw [show (fun y ↦ motion k phase ω θ y t) = (fun y ↦ tone ω θ t * tone k phase y)
      from funext fun y ↦ mul_comm (tone k phase y) (tone ω θ t)]
    exact funext (scaled_second (tone ω θ t) k phase)
  have time : second (motion k phase ω θ x) t = (-ω ^ 2 * tone k phase x) * tone ω θ t :=
    scaled_second (tone k phase x) ω θ t
  rw [time, space, scaled_second, h]
  ring

theorem wave (c k phase θ : ℝ) : Equation c 0 (motion k phase (c * k) θ) :=
  mode_equation _ _ _ _ _ _ (by ring)

def full (L : ℝ) (n : ℕ) := (n + 1 : ℝ) * π / L

def half (L : ℝ) (n : ℕ) := (2 * n + 1 : ℝ) * π / (2 * L)

theorem full_end {L : ℝ} (h : 0 < L) (n : ℕ) : tone (full L n) 0 L = 0 := by
  rw [tone, full, div_mul_cancel₀ _ h.ne', add_zero]
  simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)

theorem half_end {L : ℝ} (h : 0 < L) (n : ℕ) : tone (half L n) (π / 2) L = 0 := by
  have eq : half L n * L + π / 2 = ((n + 1 : ℕ) : ℝ) * π := by
    unfold half
    push_cast
    field_simp
    ring
  rw [tone, eq, Real.sin_nat_mul_pi]

theorem string_shape (s : StringModel) (n : ℕ) (x : ℝ) :
    tone (full s.length n) 0 x = s.shape n x := by
  unfold StringModel.shape tone full
  push_cast
  congr 1
  ring

theorem fixed (s : StringModel) (n : ℕ) (θ : ℝ) :
    let k := full s.length n
    let u := motion k 0 (s.speed * k) θ
    Equation s.speed 0 u ∧ (∀ t, u 0 t = 0 ∧ u s.length t = 0) ∧
      s.speed * k = 2 * π * (harmonic s.fundamental n).val := by
  refine ⟨wave _ _ _ _, fun t ↦ ?_, ?_⟩
  · simp [motion, full_end s.length_pos, show ∀ k, tone k 0 0 = 0 by simp [tone]]
  · simp only [StringModel.fundamental, harmonic, full]
    rw [div_mul_eq_div_div_swap]
    ring

theorem open_pipe (p : Pipe) (n : ℕ) (θ : ℝ) :
    let k := full p.length n
    let u := motion k 0 (p.speed * k) θ
    Equation p.speed 0 u ∧ (∀ t, u 0 t = 0 ∧ u p.length t = 0) ∧
      p.speed * k = 2 * π * (p.openMode n).val := by
  refine ⟨wave _ _ _ _, fun t ↦ ?_, ?_⟩
  · simp [motion, full_end p.length_pos, show ∀ k, tone k 0 0 = 0 by simp [tone]]
  · simp only [Pipe.openMode, Pipe.openFundamental, harmonic, full]
    rw [div_mul_eq_div_div_swap]
    ring

theorem stopped_pipe (p : Pipe) (n : ℕ) (θ : ℝ) :
    let k := half p.length n
    let u := motion k (π / 2) (p.speed * k) θ
    Equation p.speed 0 u ∧ (∀ t, deriv (fun x ↦ u x t) 0 = 0 ∧ u p.length t = 0) ∧
      p.speed * k = 2 * π * (p.stoppedMode n).val := by
  refine ⟨wave _ _ _ _, fun t ↦ ⟨?_, ?_⟩, ?_⟩
  · let k := half p.length n
    have hd := ((linear_arg k (π / 2) 0).sin.mul_const (tone (p.speed * k) θ t)).deriv
    change deriv (fun x ↦ sin (k * x + π / 2) * tone (p.speed * k) θ t) 0 = 0
    rw [hd]
    simp
  · simp [motion, half_end p.length_pos]
  · simp only [Pipe.stoppedMode, Pipe.stoppedFundamental, harmonic, half]
    push_cast
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    ring

theorem stiff {c k B : ℝ} (hc : 0 < c) (hk : 0 < k) (hb : 0 ≤ B) (phase θ : ℝ) :
    let ω := √(c ^ 2 * k ^ 2 + B * k ^ 4)
    Equation c B (motion k phase ω θ) ∧ (c * k < ω ↔ 0 < B) := by
  have hs := Real.sq_sqrt (show 0 ≤ c ^ 2 * k ^ 2 + B * k ^ 4 by positivity)
  refine ⟨mode_equation _ _ _ _ _ _ hs, ?_⟩
  rw [Real.lt_sqrt (mul_pos hc hk).le, mul_pow, lt_add_iff_pos_right]
  exact mul_pos_iff_of_pos_right (pow_pos hk _)

end Musiclib.Sound.Waves
