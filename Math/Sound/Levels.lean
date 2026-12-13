import Math.Sound.Modes
import Math.Sound.Room
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

def modalPressure {ι : Type} [Fintype ι] (m : ι → Mode) (phase coeff : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, coeff i * (m i).displacement (phase i) t

theorem modal_linearity {ι : Type} [Fintype ι] (m : ι → Mode) (phase a b : ι → ℝ) (c t : ℝ) :
    modalPressure m phase (fun i ↦ c * a i + b i) t =
      c * modalPressure m phase a t + modalPressure m phase b t := by
  simp only [modalPressure, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem opposite_phase (m : Mode) (phase t : ℝ) :
    m.displacement phase t + m.displacement (phase + Real.pi) t = 0 := by
  rw [Mode.displacement, Mode.displacement, ← add_assoc, Real.cos_add_pi]
  ring

structure PressureWindow where
  samples : ℕ
  step : ℝ
  impedance : ℝ
  area : ℝ
  count_pos : 0 < samples
  step_pos : 0 < step
  impedance_pos : 0 < impedance
  area_pos : 0 < area

namespace PressureWindow

def duration (w : PressureWindow) : ℝ := w.samples * w.step

def energy (w : PressureWindow) (p : Signal) : ℝ :=
  (∑ i ∈ Finset.range w.samples, p i ^ 2) * w.step * w.area / w.impedance

def watts (w : PressureWindow) (p : Signal) : ℝ := w.energy p / w.duration

def intensity (w : PressureWindow) (p : Signal) : ℝ := w.watts p / w.area

def cross (w : PressureWindow) (p q : Signal) : ℝ :=
  (∑ i ∈ Finset.range w.samples, p i * q i) / (w.samples * w.impedance)

theorem mean_square (w : PressureWindow) (p : Signal) :
    w.intensity p = (∑ i ∈ Finset.range w.samples, p i ^ 2) / (w.samples * w.impedance) := by
  have hn : (w.samples : ℝ) ≠ 0 := by exact_mod_cast w.count_pos.ne'
  have hs := w.step_pos.ne'
  have ha := w.area_pos.ne'
  have hz := w.impedance_pos.ne'
  unfold intensity watts energy duration
  field_simp

theorem gain (w : PressureWindow) (p : Signal) (g : ℝ) :
    w.intensity (fun i ↦ g * p i) = g ^ 2 * w.intensity p := by
  simp only [mean_square, mul_pow, ← Finset.mul_sum, mul_div_assoc]

theorem superposition (w : PressureWindow) (p q : Signal) :
    w.intensity (p + q) = w.intensity p + w.intensity q + 2 * w.cross p q := by
  simp only [mean_square, cross, Pi.add_apply, ← mul_div_assoc, Finset.mul_sum, ← add_div,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem additive_iff (w : PressureWindow) (p q : Signal) :
    w.intensity (p + q) = w.intensity p + w.intensity q ↔
      (∑ i ∈ Finset.range w.samples, p i * q i) = 0 := by
  have hn : 0 < (w.samples : ℝ) := by exact_mod_cast w.count_pos
  have hd := (mul_pos hn w.impedance_pos).ne'
  rw [superposition, add_eq_left]
  simp [cross, div_eq_zero_iff, hd]

theorem cancellation (w : PressureWindow) (p : Signal) (hp : 0 < w.intensity p) :
    w.intensity (p + -p) = 0 ∧ w.intensity (p + -p) < w.intensity p + w.intensity (-p) := by
  have h : w.intensity (-p) = w.intensity p := by
    change w.intensity (fun i ↦ -p i) = _
    simpa using w.gain p (-1)
  have hz : w.intensity (p + -p) = 0 := by simp [mean_square]
  rw [h, hz]
  exact ⟨rfl, add_pos hp hp⟩

theorem constant (w : PressureWindow) (a : ℝ) :
    w.intensity (fun _ ↦ a) = a ^ 2 / w.impedance := by
  rw [mean_square, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast w.count_pos.ne')

theorem opposite_sources (w : PressureWindow) :
    w.intensity ((fun _ ↦ 1) + -(fun _ ↦ 1 : Signal)) = 0 ∧
      w.intensity ((fun _ ↦ 1) + -(fun _ ↦ 1 : Signal)) <
        w.intensity (fun _ ↦ 1) + w.intensity (-(fun _ ↦ 1 : Signal)) := by
  apply w.cancellation
  rw [constant]
  exact div_pos (by norm_num) w.impedance_pos

end PressureWindow

def intensityLevel (ratio : Amplitude) : ℝ := 10 * Real.log ratio.val / Real.log 10

def pressureLevel (ratio : Amplitude) : ℝ := 20 * Real.log ratio.val / Real.log 10

theorem level_equivalence (p q z : Amplitude) :
    intensityLevel ⟨(p.val ^ 2 / z.val) / (q.val ^ 2 / z.val),
      div_pos (div_pos (pow_pos p.2 _) z.2) (div_pos (pow_pos q.2 _) z.2)⟩ =
      pressureLevel ⟨p.val / q.val, div_pos p.2 q.2⟩ := by
  change 10 * Real.log (p.val ^ 2 / z.val / (q.val ^ 2 / z.val)) / Real.log 10 =
    20 * Real.log (p.val / q.val) / Real.log 10
  rw [div_div_div_cancel_right₀ z.2.ne', ← div_pow, Real.log_pow]
  norm_num
  ring

end Musiclib.Sound
