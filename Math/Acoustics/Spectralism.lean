import Math.Acoustics.Roughness
import Mathlib.Algebra.Order.Round

/-! # 环形调制、有限阶 FM 边带和音分网格

差频和边带允许直流分量，以赫兹记录其绝对值。
-/

noncomputable section
open Musiclib.Core
namespace Musiclib.Acoustics

def ringMod (f g : Frequency) : ℝ × ℝ := (f.val + g.val, |f.val - g.val|)

def fm (f g : Frequency) (order : ℕ) : Finset ℝ :=
  (Finset.Icc (-(order : ℤ)) order).image fun (n : ℤ) ↦ |f.val + (n : ℝ) * g.val|

theorem ringMod_mem_fm (f g : Frequency) (n : ℕ) (hn : 0 < n) :
    (ringMod f g).1 ∈ fm f g n ∧ (ringMod f g).2 ∈ fm f g n := by
  constructor
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr (by omega), by
      simp [ringMod, abs_of_pos (add_pos f.2 g.2)]⟩
  · exact Finset.mem_image.mpr ⟨-1, Finset.mem_Icc.mpr (by omega), by
      simp [ringMod, sub_eq_add_neg]⟩

/-- 每全音 `n` 等分的最近格点，单位为音分。-/
def quantize (n : ℕ) (c : ℝ) : ℝ := (round (c / (200 / n)) : ℝ) * (200 / n)

theorem quantize_error {n : ℕ} (hn : 0 < n) (c : ℝ) :
    |c - quantize n c| ≤ 100 / n := by
  have h : 0 < (200 : ℝ) / n := by positivity
  have h' := mul_le_mul_of_nonneg_right (abs_sub_round (c / (200 / n))) h.le
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, sub_mul, div_mul_cancel₀ _ h.ne'] at h'
  unfold quantize
  exact h'.trans_eq (by ring)

/-- 用原分音作索引，落在同一格点的分音仍能分别追溯。-/
def Spectrum.inCents (S : Spectrum) (ref : Frequency) (p : ↥S.partials) : ℝ × Amplitude :=
  (Frequency.centsBetween ref p.val.1, p.val.2)

def Spectrum.quantized (S : Spectrum) (ref : Frequency) (n : ℕ) (p : ↥S.partials) : ℝ × Amplitude :=
  let x := S.inCents ref p
  (quantize n x.1, x.2)

theorem Spectrum.quantized_error (S : Spectrum) (ref : Frequency) {n : ℕ} (hn : 0 < n)
    (p : ↥S.partials) :
    (S.quantized ref n p).2 = p.val.2 ∧
    |Frequency.centsBetween ref p.val.1 - (S.quantized ref n p).1| ≤ 100 / n :=
  ⟨rfl, quantize_error hn _⟩

theorem quarterTone (c : ℝ) : |c - quantize 4 c| ≤ 25 := by
  simpa using quantize_error (n := 4) (by decide) c |>.trans (by norm_num : (100 : ℝ) / ↑4 ≤ 25)

theorem sixthTone (c : ℝ) : |c - quantize 6 c| ≤ 50 / 3 := by
  exact (quantize_error (n := 6) (by decide) c).trans (by norm_num)

end Musiclib.Acoustics
