import Math.Sound.Scene
import Math.Sound.Waves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real
namespace Musiclib.Sound.Oscillator

def Solves (d λ₀ : ℝ) (q v : ℝ → ℝ) := ∀ t,
  HasDerivAt q (v t) t ∧ HasDerivAt v (-2 * d * v t - λ₀ * q t) t

def energy (λ₀ : ℝ) (q v : ℝ → ℝ) (t : ℝ) := v t ^ 2 + λ₀ * q t ^ 2

variable {d λ₀ : ℝ} {q v : ℝ → ℝ}

theorem energy_deriv (h : Solves d λ₀ q v) (t : ℝ) :
    HasDerivAt (energy λ₀ q v) (-(4 * d * v t ^ 2)) t := by
  obtain ⟨hq, hv⟩ := h t
  apply ((hv.pow 2).add ((hq.pow 2).const_mul λ₀)).congr_deriv
  push_cast
  ring

theorem dissipative (h : Solves d λ₀ q v) (hd : 0 ≤ d) : Antitone (energy λ₀ q v) := by
  apply antitone_of_deriv_nonpos (fun t ↦ (energy_deriv h t).differentiableAt)
  intro t
  rw [(energy_deriv h t).deriv]
  exact neg_nonpos.mpr (by positivity)

theorem strict_iff (h : Solves d λ₀ q v) (hd : 0 ≤ d) (t : ℝ) :
    deriv (energy λ₀ q v) t < 0 ↔ 0 < d ∧ v t ≠ 0 := by
  rw [(energy_deriv h t).deriv, neg_lt_zero]
  constructor
  · intro hp
    constructor
    · exact hd.lt_of_ne fun e ↦ by simp [← e] at hp
    · intro he
      simp [he] at hp
  · rintro ⟨hd', hv⟩
    exact mul_pos (mul_pos (by norm_num) hd') (sq_pos_of_ne_zero hv)

def quadrature (m : Mode) (phase t : ℝ) :=
  (m.amplitude t).val * sin (2 * π * m.frequency.val * t + phase)

def velocity (m : Mode) (phase t : ℝ) :=
  -m.damping * m.displacement phase t - 2 * π * m.frequency.val * quadrature m phase t

theorem damped_mode (m : Mode) (phase : ℝ) :
    Solves m.damping ((2 * π * m.frequency.val) ^ 2 + m.damping ^ 2)
      (m.displacement phase) (velocity m phase) := by
  intro t
  let ω := 2 * π * m.frequency.val
  have he : HasDerivAt (fun u ↦ (m.amplitude u).val) ((m.amplitude t).val * -m.damping) t := by
    have hd : HasDerivAt (fun u ↦ -m.damping * u) (-m.damping) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-m.damping)
    simpa only [Mode.amplitude, mul_assoc] using hd.exp.const_mul m.initial.val
  have ht := Waves.linear_arg ω phase t
  have hq : HasDerivAt (m.displacement phase) (velocity m phase t) t := by
    apply (he.mul ht.cos).congr_deriv
    unfold velocity Mode.displacement quadrature ω
    ring
  have hs : HasDerivAt (quadrature m phase)
      (-m.damping * quadrature m phase t + ω * m.displacement phase t) t := by
    apply (he.mul ht.sin).congr_deriv
    unfold quadrature Mode.displacement ω
    ring
  refine ⟨hq, ?_⟩
  apply ((hq.const_mul (-m.damping)).sub (hs.const_mul ω)).congr_deriv
  unfold velocity ω
  ring

theorem mode_decay (m : Mode) (phase : ℝ) :
    Antitone (energy ((2 * π * m.frequency.val) ^ 2 + m.damping ^ 2)
      (m.displacement phase) (velocity m phase)) := dissipative (damped_mode m phase) m.passive

theorem initial_loss (m : Mode) :
    deriv (energy ((2 * π * m.frequency.val) ^ 2 + m.damping ^ 2)
      (m.displacement 0) (velocity m 0)) 0 < 0 ↔ 0 < m.damping := by
  rw [strict_iff (damped_mode m 0) m.passive]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  simp [velocity, Mode.displacement, quadrature, h.ne', m.initial.2.ne']

end Musiclib.Sound.Oscillator

namespace Musiclib.Sound.Scene

theorem normal_iff (c : Coupling) (x y λ₀ : ℝ) :
    normal c x y λ₀ ↔ (x ≠ 0 ∨ y ≠ 0) ∧ (λ₀ = c.own ∨ x + y = 0) ∧
      (λ₀ = c.own + 2 * c.spring ∨ x - y = 0) := by
  have factor (a b : ℝ) : λ₀ = a ∨ b = 0 ↔ (λ₀ - a) * b = 0 := by
    rw [mul_eq_zero, sub_eq_zero]
  simp only [normal, stiffness, Prod.mk.injEq, factor]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨h, ?_, ?_⟩
    · linear_combination -h₁ - h₂
    · linear_combination -h₁ + h₂
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨h, ?_, ?_⟩
    · linear_combination -h₁ / 2 - h₂ / 2
    · linear_combination -h₁ / 2 + h₂ / 2

theorem mode_values (c : Coupling) (λ₀ : ℝ) :
    (∃ x y, normal c x y λ₀) ↔ λ₀ = c.own ∨ λ₀ = c.own + 2 * c.spring := by
  constructor
  · rintro ⟨x, y, h⟩
    obtain ⟨ne, h₁, h₂⟩ := (normal_iff _ _ _ _).mp h
    by_contra! hn
    have a := h₁.resolve_left hn.1
    have b := h₂.resolve_left hn.2
    rcases ne with h | h <;> exact h (by linarith)
  · rintro (rfl | rfl)
    · exact ⟨_, _, (modes c).1⟩
    · exact ⟨_, _, (modes c).2⟩

theorem single_motion (c : Coupling) : normal c 1 0 c.own ↔ c.spring = 0 := by
  rw [normal_iff]
  simp

end Musiclib.Sound.Scene
