import Math.Acoustics.Roughness
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

/-- Zwicker 与 Terhardt 的临界带宽近似，频率和带宽均为 Hz。 -/
def criticalWidth (f : Frequency) : ℝ :=
  25 + 75 * (1 + 1.4 * (f.val / 1000) ^ 2) ^ (0.69 : ℝ)

theorem criticalWidth_lower (f : Frequency) : 100 ≤ criticalWidth f := by
  have h : (1 : ℝ) ≤ 1 + 1.4 * (f.val / 1000) ^ 2 := by
    exact le_add_of_nonneg_right (by positivity)
  have hp := Real.rpow_le_rpow zero_le_one h (by norm_num : (0 : ℝ) ≤ 0.69)
  rw [Real.one_rpow] at hp
  unfold criticalWidth
  linarith

/-- Glasberg 与 Moore 的等效矩形带宽，单位为 Hz。 -/
def erb (f : Frequency) : ℝ := 24.7 * (4.37 * (f.val / 1000) + 1)

theorem erb_pos (f : Frequency) : 0 < erb f := by
  have hf := f.2
  unfold erb
  positivity

theorem erb_strictMono : StrictMono erb := by
  intro f g h
  change f.val < g.val at h
  unfold erb
  linarith

/-- 振幅取均方根值，各分音按功率相加。 -/
def power (S : Spectrum) : ℝ := ∑ p ∈ S.partials, p.2.val ^ 2

theorem power_pos (S : Spectrum) : 0 < power S :=
  Finset.sum_pos (fun p _ ↦ pow_pos p.2.2 2) S.nonempty

def inBandPower (f : Frequency) (width : ℝ) (p : Partial) : ℝ :=
  if |p.1.val - f.val| ≤ width / 2 then p.2.val ^ 2 else 0

def bandPower (S : Spectrum) (f : Frequency) (width : ℝ) : ℝ :=
  ∑ p ∈ S.partials, inBandPower f width p

theorem bandPower_nonneg (S : Spectrum) (f : Frequency) (w : ℝ) : 0 ≤ bandPower S f w := by
  apply Finset.sum_nonneg
  intro p _
  unfold inBandPower
  split <;> positivity

theorem bandPower_le (S : Spectrum) (f : Frequency) (w : ℝ) : bandPower S f w ≤ power S := by
  apply Finset.sum_le_sum
  intro p _
  unfold inBandPower
  split
  · exact le_rfl
  · exact sq_nonneg _

theorem bandPower_mono (S : Spectrum) (f : Frequency) : Monotone (bandPower S f) := by
  intro u v huv
  apply Finset.sum_le_sum
  intro p _
  unfold inBandPower
  by_cases h : |p.1.val - f.val| ≤ u / 2
  · rw [ite_eq_left h, ite_eq_left (h.trans (by linarith : u / 2 ≤ v / 2))]
  · rw [ite_eq_right h]
    split <;> positivity

def powerFraction (S : Spectrum) (f : Frequency) (w : ℝ) : ℝ := bandPower S f w / power S

theorem powerFraction_bounds (S : Spectrum) (f : Frequency) (w : ℝ) :
    powerFraction S f w ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (bandPower_nonneg S f w) (power_pos S).le,
    (div_le_one (power_pos S)).mpr (bandPower_le S f w)⟩

structure MaskingModel where
  quietPower : ℝ
  ratio : ℝ
  quiet_nonneg : 0 ≤ quietPower
  ratio_pos : 0 < ratio

namespace MaskingModel

def threshold (m : MaskingModel) (masker : Spectrum) (f : Frequency) (w : ℝ) : ℝ :=
  m.quietPower + m.ratio * bandPower masker f w

theorem threshold_mono (m : MaskingModel) (S : Spectrum) (f : Frequency) :
    Monotone (m.threshold S f) := by
  intro u v h
  unfold threshold
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bandPower_mono S f h) m.ratio_pos.le)

def Masked (m : MaskingModel) (masker : Spectrum) (probe : Partial) (w : ℝ) : Prop :=
  m.quietPower < probe.2.val ^ 2 ∧ probe.2.val ^ 2 ≤ m.threshold masker probe.1 w

theorem masked_iff (m : MaskingModel) (S : Spectrum) (p : Partial) (w : ℝ)
    (ha : m.quietPower < p.2.val ^ 2) :
    m.Masked S p w ↔ (p.2.val ^ 2 - m.quietPower) / m.ratio ≤ bandPower S p.1 w := by
  rw [Masked, and_iff_right ha, threshold, div_le_iff₀ m.ratio_pos, mul_comm _ m.ratio]
  constructor <;> intro h <;> linarith

theorem clear_outside (m : MaskingModel) (S : Spectrum) (p : Partial) (w : ℝ)
    (h : ∀ q ∈ S.partials, w / 2 < |q.1.val - p.1.val|) : ¬ m.Masked S p w := by
  have hb : bandPower S p.1 w = 0 :=
    Finset.sum_eq_zero fun q hq ↦ ite_eq_right (not_le.mpr (h q hq))
  rintro ⟨h₁, h₂⟩
  rw [threshold, hb, mul_zero, add_zero] at h₂
  exact h₁.not_ge h₂

end MaskingModel

def pureTone (p : Partial) : Spectrum := ⟨{p}, Finset.singleton_nonempty _⟩

private def probe : Partial := (⟨1000, by norm_num⟩, ⟨1, by norm_num⟩)
private def maskerAt (f : Frequency) : Spectrum := pureTone (f, ⟨2, by norm_num⟩)
private def listener : MaskingModel := ⟨0, 1 / 2, by norm_num, by norm_num⟩

theorem near_masked : listener.Masked (maskerAt ⟨1050, by norm_num⟩) probe (erb probe.1) := by
  norm_num [MaskingModel.Masked, MaskingModel.threshold, listener, bandPower, inBandPower,
    maskerAt, probe, pureTone, erb, abs_of_pos]

theorem far_clear : ¬ listener.Masked (maskerAt ⟨1200, by norm_num⟩) probe (erb probe.1) := by
  norm_num [MaskingModel.Masked, MaskingModel.threshold, listener, bandPower, inBandPower,
    maskerAt, probe, pureTone, erb, abs_of_pos]

/-- 40 phon 及以上的响度级到响度的近似换算。 -/
def sone (phon : ℝ) : ℝ := (2 : ℝ) ^ ((phon - 40) / 10)

theorem sone_strictMono : StrictMono sone := by
  intro x y h
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by linarith : (x - 40) / 10 < (y - 40) / 10)

@[simp] theorem sone_reference : sone 40 = 1 := by simp [sone]

theorem sone_doubling (x : ℝ) : sone (x + 10) = 2 * sone x := by
  unfold sone
  rw [show (x + 10 - 40) / 10 = 1 + (x - 40) / 10 by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]

end Musiclib.Sound
