import Math.Sound.Room
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Musiclib.Core
namespace Musiclib.Sound

/-- 水平面远场平面波，方位角从正前方向右量取。 -/
structure ReceiverPair where
  spacing : ℝ
  speed : ℝ
  spacing_pos : 0 < spacing
  speed_pos : 0 < speed

namespace ReceiverPair

def maxDelay (r : ReceiverPair) : ℝ := r.spacing / r.speed

theorem maxDelay_pos (r : ReceiverPair) : 0 < r.maxDelay := div_pos r.spacing_pos r.speed_pos

def itd (r : ReceiverPair) (θ : ℝ) : ℝ := r.maxDelay * Real.sin θ

theorem itd_bound (r : ReceiverPair) (θ : ℝ) : |r.itd θ| ≤ r.maxDelay := by
  rw [itd, abs_mul, abs_of_pos r.maxDelay_pos]
  exact mul_le_of_le_one_right r.maxDelay_pos.le (Real.abs_sin_le_one θ)

theorem itd_side (r : ReceiverPair) : r.itd (Real.pi / 2) = r.maxDelay := by simp [itd]

theorem itd_mirror (r : ReceiverPair) (θ : ℝ) : r.itd (-θ) = -r.itd θ := by simp [itd]

theorem front_back (r : ReceiverPair) (θ : ℝ) : r.itd (Real.pi - θ) = r.itd θ := by
  rw [itd, itd, Real.sin_pi_sub]

theorem itd_not_injective (r : ReceiverPair) : ¬ Function.Injective r.itd := by
  intro h
  have he : r.itd Real.pi = r.itd 0 := by simpa using r.front_back 0
  exact Real.pi_pos.ne' (h he)

def phaseDelay (r : ReceiverPair) (f : Frequency) (θ : ℝ) : ℝ :=
  2 * Real.pi * f.val * r.itd θ

theorem phase_unwrapped (r : ReceiverPair) (f : Frequency) (θ : ℝ)
    (h : 2 * f.val * r.maxDelay < 1) : |r.phaseDelay f θ| < Real.pi := by
  have hp : 0 < 2 * Real.pi * f.val := mul_pos (mul_pos (by norm_num) Real.pi_pos) f.2
  rw [phaseDelay, abs_mul, abs_of_pos hp]
  calc
    _ ≤ 2 * Real.pi * f.val * r.maxDelay := mul_le_mul_of_nonneg_left (r.itd_bound θ) hp.le
    _ = Real.pi * (2 * f.val * r.maxDelay) := by ring
    _ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos h

end ReceiverPair

structure Binaural where
  left : Measurement
  right : Measurement
  sameWindow : left.samples = right.samples

namespace Binaural

def listen (b : Binaural) (x : Signal) : Signal × Signal :=
  (convolve b.left.response x, convolve b.right.response x)

@[simp] theorem listen_impulse (b : Binaural) :
    b.listen impulse = (b.left.response, b.right.response) := by simp [listen]

def swap (b : Binaural) : Binaural := ⟨b.right, b.left, b.sameWindow.symm⟩

def ild (b : Binaural) : ℝ :=
  10 * Real.logb 10 (tailEnergy b.right.response b.right.samples 0 /
    tailEnergy b.left.response b.left.samples 0)

theorem ild_swap (b : Binaural) : b.swap.ild = -b.ild := by
  simp only [ild, swap, Real.logb_div b.left.excited.ne' b.right.excited.ne',
    Real.logb_div b.right.excited.ne' b.left.excited.ne']
  ring

theorem ild_pos_iff (b : Binaural) : 0 < b.ild ↔
    tailEnergy b.left.response b.left.samples 0 <
      tailEnergy b.right.response b.right.samples 0 := by
  rw [ild, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 10),
    Real.logb_pos_iff (by norm_num : (1 : ℝ) < 10) (div_pos b.right.excited b.left.excited),
    one_lt_div b.left.excited]

theorem identical_ears (m : Measurement) : (Binaural.mk m m rfl).ild = 0 := by
  simp [ild, div_self m.excited.ne']

theorem stronger_right :
    0 < (Binaural.mk (Measurement.oneReflection 0)
      (Measurement.oneReflection (1 / 2)) rfl).ild := by
  rw [ild_pos_iff]
  norm_num [Measurement.oneReflection, tailEnergy, Finset.sum_range_succ, echo, impulse, tap]

end Binaural
end Musiclib.Sound
