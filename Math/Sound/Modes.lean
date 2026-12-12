import Math.Acoustics.Roughness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

/-- 模态编号从零开始，编号 `n` 对应第 `n + 1` 次谐波。 -/
def harmonic (f : Frequency) (n : ℕ) : Frequency :=
  ⟨(n + 1 : ℝ) * f.val, mul_pos (by positivity) f.2⟩

@[simp] theorem harmonic_zero (f : Frequency) : harmonic f 0 = f := by
  apply Subtype.ext
  simp [harmonic]

theorem harmonic_strictMono (f : Frequency) : StrictMono (harmonic f) := by
  intro i j h
  change ((i : ℝ) + 1) * f.val < ((j : ℝ) + 1) * f.val
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ h) f.2

theorem harmonic_mem {n : ℕ} (f : Frequency) (a : Fin (n + 1) → Amplitude) (i : Fin (n + 1)) :
    (harmonic f i.val, a i) ∈ (harmonicSpectrum f a).partials := by
  classical
  simp only [harmonicSpectrum, stretchedSpectrum, Finset.mem_image, Real.rpow_one]
  exact ⟨i, Finset.mem_univ _, rfl⟩

structure StringModel where
  length : ℝ
  tension : ℝ
  linearDensity : ℝ
  length_pos : 0 < length
  tension_pos : 0 < tension
  density_pos : 0 < linearDensity

namespace StringModel

def speed (s : StringModel) : ℝ := Real.sqrt (s.tension / s.linearDensity)

theorem speed_pos (s : StringModel) : 0 < s.speed :=
  Real.sqrt_pos.mpr (div_pos s.tension_pos s.density_pos)

def fundamental (s : StringModel) : Frequency :=
  ⟨s.speed / (2 * s.length), div_pos s.speed_pos (mul_pos (by norm_num) s.length_pos)⟩

theorem tension_law (s : StringModel) :
    (s.fundamental.val * (2 * s.length)) ^ 2 * s.linearDensity = s.tension := by
  have hl : 0 < 2 * s.length := mul_pos (by norm_num) s.length_pos
  change (s.speed / _ * _) ^ 2 * _ = _
  rw [div_mul_cancel₀ _ hl.ne', speed, Real.sq_sqrt (div_pos s.tension_pos s.density_pos).le,
    div_mul_cancel₀ _ s.density_pos.ne']

theorem shorter_higher (s t : StringModel) (hc : s.speed = t.speed) (hl : s.length < t.length) :
    t.fundamental.val < s.fundamental.val := by
  unfold fundamental
  simp only [hc]
  exact div_lt_div_of_pos_left t.speed_pos (mul_pos (by norm_num) s.length_pos)
    (mul_lt_mul_of_pos_left hl (by norm_num))

def shape (s : StringModel) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (x / s.length))

theorem fixed_ends (s : StringModel) (n : ℕ) : s.shape n 0 = 0 ∧ s.shape n s.length = 0 := by
  constructor
  · simp [shape]
  · rw [shape, div_self s.length_pos.ne', mul_one, Real.sin_nat_mul_pi]

theorem fundamental_antinode (s : StringModel) : s.shape 0 (s.length / 2) = 1 := by
  have h : s.length / 2 / s.length = 1 / 2 := by
    rw [div_right_comm, div_self s.length_pos.ne']
  rw [shape, h]
  simpa [div_eq_mul_inv] using Real.sin_pi_div_two

end StringModel

structure Pipe where
  length : ℝ
  speed : ℝ
  length_pos : 0 < length
  speed_pos : 0 < speed

namespace Pipe

def openFundamental (p : Pipe) : Frequency :=
  ⟨p.speed / (2 * p.length), div_pos p.speed_pos (mul_pos (by norm_num) p.length_pos)⟩

def stoppedFundamental (p : Pipe) : Frequency :=
  ⟨p.speed / (4 * p.length), div_pos p.speed_pos (mul_pos (by norm_num) p.length_pos)⟩

def openMode (p : Pipe) (n : ℕ) : Frequency := harmonic p.openFundamental n

def stoppedMode (p : Pipe) (n : ℕ) : Frequency := harmonic p.stoppedFundamental (2 * n)

theorem open_octave (p : Pipe) : p.openMode 1 = Frequency.octaveRatio * p.openMode 0 := by
  rw [openMode, openMode, harmonic_zero]
  apply Subtype.ext
  change ((1 : ℕ) + 1 : ℝ) * _ = 2 * _
  norm_num

theorem closing_halves (p : Pipe) : p.openMode 0 = Frequency.octaveRatio * p.stoppedMode 0 := by
  simp only [openMode, stoppedMode, mul_zero, harmonic_zero]
  apply Subtype.ext
  change p.speed / (2 * p.length) = 2 * (p.speed / (4 * p.length))
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
  ring

theorem stopped_no_octave (p : Pipe) (n : ℕ) :
    p.stoppedMode n ≠ Frequency.octaveRatio * p.stoppedMode 0 := by
  intro h
  have he := congrArg Subtype.val h
  simp only [stoppedMode, mul_zero, harmonic_zero] at he
  change (((2 * n : ℕ) : ℝ) + 1) * p.stoppedFundamental.val =
    2 * p.stoppedFundamental.val at he
  have he' := mul_right_cancel₀ p.stoppedFundamental.2.ne' he
  have hn : 2 * n + 1 = 2 := by exact_mod_cast he'
  omega

end Pipe

structure Mode where
  frequency : Frequency
  initial : Amplitude
  damping : ℝ
  passive : 0 ≤ damping

namespace Mode

def amplitude (m : Mode) (t : ℝ) : Amplitude :=
  ⟨m.initial.val * Real.exp (-m.damping * t), mul_pos m.initial.2 (Real.exp_pos _)⟩

@[simp] theorem amplitude_zero (m : Mode) : m.amplitude 0 = m.initial := by
  apply Subtype.ext
  simp [amplitude]

theorem amplitude_antitone (m : Mode) : Antitone (fun t ↦ (m.amplitude t).val) := by
  intro s t h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr m.passive))) m.initial.2.le

theorem amplitude_bound (m : Mode) {t : ℝ} (ht : 0 ≤ t) :
    (m.amplitude t).val ≤ m.initial.val := by
  simpa using m.amplitude_antitone ht

theorem undamped (m : Mode) (h : m.damping = 0) (t : ℝ) : m.amplitude t = m.initial := by
  apply Subtype.ext
  simp [amplitude, h]

theorem faster_decay (m k : Mode) (h : m.damping < k.damping) {t : ℝ} (ht : 0 < t) :
    (k.amplitude t).val / k.initial.val < (m.amplitude t).val / m.initial.val := by
  simp only [amplitude, mul_div_cancel_left₀ _ k.initial.2.ne',
    mul_div_cancel_left₀ _ m.initial.2.ne']
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) ht)

def displacement (m : Mode) (phase t : ℝ) : ℝ :=
  (m.amplitude t).val * Real.cos (2 * Real.pi * m.frequency.val * t + phase)

theorem displacement_bound (m : Mode) (phase : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |m.displacement phase t| ≤ m.initial.val := by
  rw [displacement, abs_mul, abs_of_pos (m.amplitude t).2]
  exact (mul_le_of_le_one_right (m.amplitude t).2.le (Real.abs_cos_le_one _)).trans
    (m.amplitude_bound ht)

end Mode

def modalSpectrum {n : ℕ} (m : Fin (n + 1) → Mode) (t : ℝ) : Spectrum := by
  classical
  let component (i : Fin (n + 1)) : Partial := ((m i).frequency, (m i).amplitude t)
  exact ⟨Finset.univ.image component,
    ⟨component 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩

theorem modalSpectrum_mem {n : ℕ} (m : Fin (n + 1) → Mode) (t : ℝ) (i : Fin (n + 1)) :
    ((m i).frequency, (m i).amplitude t) ∈ (modalSpectrum m t).partials := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

end Musiclib.Sound
