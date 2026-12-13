import Math.Sound.Gain
import Math.Sound.Scene

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

theorem bandPower_pos_iff (s : Spectrum) (f : Frequency) (w : ℝ) :
    0 < bandPower s f w ↔ ∃ q ∈ s.partials, |q.1.val - f.val| ≤ w / 2 := by
  constructor
  · intro h
    by_contra! he
    have hz : bandPower s f w = 0 :=
      Finset.sum_eq_zero fun q hq ↦ ite_eq_right (not_le.mpr (he q hq))
    exact h.ne' hz
  · rintro ⟨q, hq, h⟩
    have hpos : 0 < inBandPower f w q := by
      rw [inBandPower, ite_eq_left h]
      exact pow_pos q.2.2 _
    refine hpos.trans_le (Finset.single_le_sum (f := inBandPower f w) ?_ hq)
    intro a _
    unfold inBandPower
    split <;> positivity

theorem bandPower_strict_iff (s : Spectrum) (f : Frequency) {u v : ℝ} (h : u ≤ v) :
    bandPower s f u < bandPower s f v ↔
      ∃ q ∈ s.partials, u / 2 < |q.1.val - f.val| ∧ |q.1.val - f.val| ≤ v / 2 := by
  constructor
  · intro lt
    by_contra! no
    apply lt.ne
    apply Finset.sum_congr rfl
    intro q hq
    unfold inBandPower
    by_cases hu : |q.1.val - f.val| ≤ u / 2
    · rw [ite_eq_left hu, ite_eq_left (hu.trans (by linarith : u / 2 ≤ v / 2))]
    rw [ite_eq_right hu, ite_eq_right (not_le.mpr (no q hq (not_le.mp hu)))]
  · rintro ⟨q, hq, hu, hv⟩
    apply Finset.sum_lt_sum
    · intro p _
      unfold inBandPower
      by_cases h₁ : |p.1.val - f.val| ≤ u / 2
      · rw [ite_eq_left h₁, ite_eq_left (h₁.trans (by linarith : u / 2 ≤ v / 2))]
      rw [ite_eq_right h₁]
      split <;> positivity
    refine ⟨q, hq, ?_⟩
    rw [inBandPower, inBandPower, ite_eq_right (not_le.mpr hu), ite_eq_left hv]
    exact pow_pos q.2.2 _

namespace Scene

theorem retained_bounds (d : Decay) (lag : ℝ) : retained d lag ∈ Set.Ioc (0 : ℝ) 1 := by
  have h : 0 ≤ (if 0 ≤ lag then d.forward else d.backward) := by
    split
    · exact d.pos.1.le
    · exact d.pos.2.le
  have hm := mul_nonneg (abs_nonneg lag) h
  unfold retained
  exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

theorem compressed_iff (m : MaskingModel) (d : Decay) (lag : ℝ) (s : Spectrum) (p : Partial)
    (w : ℝ) :
    (Real.sqrt m.quietPower < Real.sqrt (p.2.val ^ 2) ∧
      Real.sqrt (p.2.val ^ 2) ≤ Real.sqrt
        (m.quietPower + m.ratio * bandPower s p.1 w * retained d lag)) ↔
      temporal m d lag s p w := by
  unfold temporal
  rw [Real.sqrt_lt_sqrt_iff m.quiet_nonneg, Real.sqrt_le_sqrt_iff
    (add_nonneg m.quiet_nonneg (mul_nonneg (mul_nonneg m.ratio_pos.le (bandPower_nonneg _ _ _))
      (retained_bounds d lag).1.le))]

theorem masked_in_band {m : MaskingModel} {d : Decay} {lag w : ℝ} {s : Spectrum} {p : Partial}
    (h : temporal m d lag s p w) : ∃ q ∈ s.partials, |q.1.val - p.1.val| ≤ w / 2 := by
  apply (bandPower_pos_iff _ _ _).mp
  by_contra! le
  have eq := le_antisymm le (bandPower_nonneg _ _ _)
  obtain ⟨ha, hb⟩ := h
  rw [eq, mul_zero, zero_mul, add_zero] at hb
  exact ha.not_ge hb

theorem wider {m : MaskingModel} {d : Decay} {lag u v : ℝ} {s : Spectrum} {p : Partial}
    (hu : temporal m d lag s p u) (le : u ≤ v) : temporal m d lag s p v := by
  refine ⟨hu.1, hu.2.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bandPower_mono s p.1 le) m.ratio_pos.le)
    (retained_bounds d lag).1.le

theorem masked_simultaneously {m : MaskingModel} {d : Decay} {lag w : ℝ} {s : Spectrum}
    {p : Partial} (h : temporal m d lag s p w) : m.Masked s p w := by
  exact ⟨h.1, h.2.trans (add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg m.ratio_pos.le (bandPower_nonneg _ _ _)) (retained_bounds d lag).2))⟩

theorem louder_masker {m : MaskingModel} {d : Decay} {lag w : ℝ} {s : Spectrum} {p : Partial}
    (h : temporal m d lag s p w) (g : Amplitude) (hg : 1 ≤ g.val) :
    temporal m d lag (gain g s) p w := by
  refine ⟨h.1, h.2.trans (add_le_add le_rfl ?_)⟩
  rw [bandPower_gain]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (bandPower_nonneg _ _ _) (one_le_pow₀ hg)) m.ratio_pos.le)
    (retained_bounds d lag).1.le

def adjustQuiet (m : MaskingModel) (g : Amplitude) : MaskingModel :=
  ⟨m.quietPower / g.val ^ 2, m.ratio, div_nonneg m.quiet_nonneg (sq_nonneg _), m.ratio_pos⟩

theorem temporal_gain (m : MaskingModel) (g : Amplitude) (d : Decay) (lag : ℝ)
    (s : Spectrum) (p : Partial) (w : ℝ) :
    temporal m d lag (gain g s) (amplify g p) w ↔ temporal (adjustQuiet m g) d lag s p w := by
  have hg := pow_pos g.2 2
  have e : (amplify g p).2.val = g.val * p.2.val := rfl
  have f : (amplify g p).1 = p.1 := rfl
  simp only [temporal, adjustQuiet, e, f, bandPower_gain, mul_pow, div_lt_iff₀ hg]
  rw [mul_comm (p.2.val ^ 2)]
  apply and_congr_right
  intro _
  rw [show m.quietPower + m.ratio * (g.val ^ 2 * bandPower s p.1 w) * retained d lag =
      g.val ^ 2 * (m.quietPower / g.val ^ 2 + m.ratio * bandPower s p.1 w * retained d lag)
    by rw [mul_add (g.val ^ 2), mul_div_cancel₀ _ hg.ne']; ring]
  exact mul_le_mul_iff_right₀ hg

theorem fixed_threshold :
    let m : MaskingModel := ⟨3 / 4, 1 / 2, by norm_num, by norm_num⟩
    let d : Decay := ⟨1, 3, by norm_num⟩
    let p : Partial := (⟨440, by norm_num⟩, ⟨1, by norm_num⟩)
    let g : Amplitude := ⟨2, by norm_num⟩
    temporal m d 0 (pureTone p) p 100 ∧
      ¬ temporal m d 0 (gain g (pureTone p)) (amplify g p) 100 := by
  dsimp only
  rw [temporal_gain]
  norm_num [temporal, adjustQuiet, retained, pureTone, bandPower, inBandPower]

theorem no_static_decoder :
    ¬ ∃ f : Spectrum → Partial → Prop, ∀ (s : Spectrum) (p : Partial) (lag : ℝ),
      f s p ↔ temporal ⟨0, 1 / 2, by norm_num, by norm_num⟩
        ⟨1, 3, by norm_num⟩ lag s p 100 := by
  rintro ⟨f, hf⟩
  exact asymmetry.2 ((hf _ _ (-1)).mp ((hf _ _ 1).mpr asymmetry.1))

end Scene
end Musiclib.Sound
