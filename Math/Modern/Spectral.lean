import Math.Acoustics.Spectralism
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace Musiclib.Modern
open Musiclib.Core Musiclib.Acoustics

variable {n : ℕ} {x y r : ℝ}

def cell (n : ℕ) (k : ℤ) (x : ℝ) :=
  x / (200 / n) ∈ Set.Ico ((k : ℝ) - 1 / 2) (k + 1 / 2)

theorem merge (hn : 0 < n) : quantize n x = quantize n y ↔ ∃ k, cell n k x ∧ cell n k y := by
  have h : 0 < (200 : ℝ) / n := by positivity
  unfold quantize cell
  rw [mul_left_inj' h.ne', Int.cast_inj]
  simp only [← round_eq_iff]
  exact ⟨fun e ↦ ⟨_, e, rfl⟩, fun ⟨_, a, b⟩ ↦ a.trans b.symm⟩

theorem ordered (hn : 0 < n) : Monotone (quantize n) := by
  intro a b hab
  have h : 0 < (200 : ℝ) / n := by positivity
  apply mul_le_mul_of_nonneg_right _ h.le
  apply Int.cast_le.mpr
  rw [round_eq, round_eq]
  exact Int.floor_mono (add_le_add_left (div_le_div_of_nonneg_right hab h.le) _)

theorem separated (hn : 0 < n) (gap : 200 / (n : ℝ) ≤ y - x) :
    quantize n x < quantize n y := by
  have h : 0 < (200 : ℝ) / n := by positivity
  refine (ordered hn (show x ≤ y by linarith)).lt_of_ne ?_
  intro e
  obtain ⟨k, a, b⟩ := (merge hn).mp e
  have t := (le_div_iff₀ h).2 (show 1 * (200 / (n : ℝ)) ≤ y - x by linarith)
  rw [sub_div] at t
  linarith [a.1, b.2]

theorem pitch_order (hn : 0 < n) (base f g : Frequency) (h : f.val ≤ g.val) :
    quantize n (Frequency.centsBetween base f) ≤ quantize n (Frequency.centsBetween base g) := by
  apply ordered hn
  unfold Frequency.centsBetween Frequency.cents Real.logb
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact Real.log_le_log (div_pos f.2 base.2) (div_le_div_of_nonneg_right h base.2.le)

theorem pitch_strict_iff (hn : 0 < n) (base f g : Frequency) (h : f.val ≤ g.val) :
    quantize n (Frequency.centsBetween base f) < quantize n (Frequency.centsBetween base g) ↔
    ¬ ∃ k, cell n k (Frequency.centsBetween base f) ∧ cell n k (Frequency.centsBetween base g) := by
  constructor
  · intro hlt he
    exact (ne_of_lt hlt) ((merge hn).mpr he)
  · intro distinct
    exact lt_of_le_of_ne (pitch_order hn base f g h) (fun he ↦ distinct ((merge hn).mp he))

theorem quarter_grid : quantize 4 0 = quantize 4 24 ∧ quantize 4 25 = 50 := by
  refine ⟨(merge (by decide : 0 < 4)).mpr ⟨0, ?_⟩, ?_⟩
  · norm_num [cell, Set.mem_Ico]
  · have h : round ((25 : ℝ) / (200 / (↑(4 : ℕ) : ℝ))) = 1 := by
      rw [round_eq_iff]
      norm_num [Set.mem_Ico]
    rw [quantize, h]
    norm_num

def partialHz (f : Frequency) (k : ℕ) (detune : ℝ) := (k + 1 : ℝ) * f.val + detune

theorem partial_error (f : Frequency) (k : ℕ) (ε : ℝ) (h : |x| ≤ ε) :
    |partialHz f k x - partialHz f k 0| ≤ ε := by simpa [partialHz] using h

theorem partial_order (f : Frequency) (k : ℕ) (ε : ℝ) (hx : |x| ≤ ε) (hy : |y| ≤ ε)
    (h : 2 * ε < f.val) : partialHz f k x < partialHz f (k + 1) y := by
  unfold partialHz
  push_cast
  linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]

def samples (r f : ℝ) (k : ℕ) := Circle.exp (f / r * (2 * Real.pi)) ^ k

theorem alias_iff (hr : 0 < r) : samples r x = samples r y ↔ ∃ m : ℤ, x = y + m * r := by
  have hp : 0 < 2 * Real.pi := by positivity
  constructor
  · intro h
    have e := congrFun h 1
    simp only [samples, pow_one, Circle.exp_eq_exp] at e
    obtain ⟨m, hm⟩ := e
    rw [← add_mul, mul_left_inj' hp.ne'] at hm
    exact ⟨m, by rw [(div_eq_iff hr.ne').mp hm, add_mul, div_mul_cancel₀ _ hr.ne']⟩
  · rintro ⟨m, rfl⟩
    funext k
    unfold samples
    congr 1
    apply Circle.exp_eq_exp.mpr
    exact ⟨m, by rw [add_div, mul_div_cancel_right₀ _ hr.ne', add_mul]⟩

theorem in_band (hr : 0 < r) (a : ℝ) : Set.InjOn (samples r) (Set.Ico a (a + r)) := by
  intro f hf g hg e
  obtain ⟨m, hm⟩ := (alias_iff hr).mp e
  rcases lt_trichotomy m 0 with h | h | h
  · have t : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [hf.1, hg.2, mul_le_mul_of_nonneg_right t hr.le]
  · simpa [h] using hm
  · have t : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [hf.2, hg.1, mul_le_mul_of_nonneg_right t hr.le]

theorem sidebands (f g : Frequency) (hr : 0 < r) (h : f.val + n * g.val < r) :
    Set.InjOn (samples r) (↑(fm f g n) : Set ℝ) := by
  apply (in_band hr 0).mono
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hi
  have l : -(n : ℝ) ≤ i := by exact_mod_cast lo
  have u : (i : ℝ) ≤ n := by exact_mod_cast up
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [f.2, mul_le_mul_of_nonneg_right l g.2.le]
  · linarith [mul_le_mul_of_nonneg_right u g.2.le]

theorem fm_alias_across_band :
    samples 220 110 = samples 220 330 ∧
      (110 : ℝ) ∈ Set.Ico 0 220 ∧ ¬ (330 : ℝ) ∈ Set.Ico 0 220 := by
  refine ⟨(alias_iff (by norm_num : (0 : ℝ) < 220)).mpr ⟨-1, by norm_num⟩, ?_⟩
  norm_num [Set.mem_Ico]

theorem fm_sampling :
    let f : Frequency := ⟨220, by norm_num⟩
    let g : Frequency := ⟨110, by norm_num⟩
    Set.InjOn (samples 8000) (↑(fm f g 1) : Set ℝ) ∧
      ¬ Set.InjOn (samples 220) (↑(fm f g 1) : Set ℝ) := by
  intro f g
  refine ⟨sidebands f g (by norm_num) (by norm_num [f, g]), ?_⟩
  intro h
  have pair := ringMod_mem_fm f g 1 (by decide)
  have a : (330 : ℝ) ∈ fm f g 1 := by simpa [ringMod, f, g] using pair.1
  have b : (110 : ℝ) ∈ fm f g 1 := by simpa [ringMod, f, g] using pair.2
  exact (by norm_num : (330 : ℝ) ≠ 110) (h a b fm_alias_across_band.1.symm)

end Musiclib.Modern
