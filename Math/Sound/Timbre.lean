import Math.Sound.Hearing
import Mathlib.Algebra.BigOperators.Field

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

def spectralWeight (S : Spectrum) (p : Partial) : ℝ := p.2.val ^ 2 / power S

theorem spectralWeight_pos (S : Spectrum) (p : Partial) : 0 < spectralWeight S p :=
  div_pos (pow_pos p.2.2 2) (power_pos S)

theorem weights_normalized (S : Spectrum) : (∑ p ∈ S.partials, spectralWeight S p) = 1 := by
  unfold spectralWeight
  rw [← Finset.sum_div]
  exact div_self (power_pos S).ne'

def centroid (S : Spectrum) : ℝ := ∑ p ∈ S.partials, spectralWeight S p * p.1.val

theorem centroid_pos (S : Spectrum) : 0 < centroid S :=
  Finset.sum_pos (fun p _ ↦ mul_pos (spectralWeight_pos S p) p.1.2) S.nonempty

theorem centroid_bounds (S : Spectrum) {lo hi : ℝ}
    (h : ∀ p ∈ S.partials, p.1.val ∈ Set.Icc lo hi) : centroid S ∈ Set.Icc lo hi := by
  have hw (x : ℝ) : (∑ p ∈ S.partials, spectralWeight S p * x) = x := by
    rw [← Finset.sum_mul, weights_normalized, one_mul]
  constructor
  · calc
      lo = ∑ p ∈ S.partials, spectralWeight S p * lo := (hw _).symm
      _ ≤ centroid S := Finset.sum_le_sum fun p hp ↦
        mul_le_mul_of_nonneg_left (h p hp).1 (spectralWeight_pos S p).le
  · calc
      centroid S ≤ ∑ p ∈ S.partials, spectralWeight S p * hi := Finset.sum_le_sum fun p hp ↦
        mul_le_mul_of_nonneg_left (h p hp).2 (spectralWeight_pos S p).le
      _ = hi := hw _

theorem power_scale (r : Frequency) (S : Spectrum) : power (scale r S) = power S := by
  simp only [power, scale, Finset.sum_map]
  rfl

theorem centroid_scale (r : Frequency) (S : Spectrum) :
    centroid (scale r S) = r.val * centroid S := by
  unfold centroid spectralWeight
  rw [power_scale, Finset.mul_sum]
  simp only [scale, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change p.2.val ^ 2 / power S * (r.val * p.1.val) = r.val * (p.2.val ^ 2 / power S * p.1.val)
  ring

@[simp] theorem centroid_pureTone (p : Partial) : centroid (pureTone p) = p.1.val := by
  have h : spectralWeight (pureTone p) p = 1 := by
    simpa only [pureTone, Finset.sum_singleton] using weights_normalized (pureTone p)
  simpa only [centroid, pureTone, Finset.sum_singleton, one_mul] using
    congrArg (fun w ↦ w * p.1.val) h

structure Envelope where
  attack : ℝ
  decay : ℝ
  sustain : ℝ
  hold : ℝ
  release : ℝ
  attack_pos : 0 < attack
  decay_pos : 0 < decay
  sustain_bounds : sustain ∈ Set.Icc (0 : ℝ) 1
  hold_nonneg : 0 ≤ hold
  release_pos : 0 < release

namespace Envelope

def keyOff (e : Envelope) : ℝ := e.attack + e.decay + e.hold

private def clip (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clip_bounds (x : ℝ) : clip x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def value (e : Envelope) (t : ℝ) : ℝ :=
  if t ≤ e.attack then clip (t / e.attack)
  else if t ≤ e.attack + e.decay then
    e.sustain + (1 - e.sustain) * clip ((e.attack + e.decay - t) / e.decay)
  else e.sustain * clip ((e.keyOff + e.release - t) / e.release)

theorem value_bounds (e : Envelope) (t : ℝ) : e.value t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hs, hu⟩ := e.sustain_bounds
  unfold value
  split
  · exact clip_bounds _
  split
  · obtain ⟨hl, hh⟩ := clip_bounds ((e.attack + e.decay - t) / e.decay)
    constructor
    · exact add_nonneg hs (mul_nonneg (sub_nonneg.mpr hu) hl)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr hu) hh]
  · obtain ⟨hl, hh⟩ := clip_bounds ((e.keyOff + e.release - t) / e.release)
    exact ⟨mul_nonneg hs hl, (mul_le_of_le_one_right hs hh).trans hu⟩

theorem before_attack (e : Envelope) {t : ℝ} (h : t ≤ 0) : e.value t = 0 := by
  rw [value, ite_eq_left (h.trans e.attack_pos.le), clip]
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h e.attack_pos.le))

theorem attack_level (e : Envelope) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    e.value (u * e.attack) = u := by
  have ht := mul_le_of_le_one_left e.attack_pos.le hu.2
  rw [value, ite_eq_left ht, clip, mul_div_cancel_right₀ _ e.attack_pos.ne',
    min_eq_right hu.2, max_eq_right hu.1]

theorem peak (e : Envelope) : e.value e.attack = 1 := by
  simpa using e.attack_level (u := 1) ⟨zero_le_one, le_rfl⟩

theorem plateau (e : Envelope) {t : ℝ} (hl : e.attack + e.decay ≤ t) (hh : t ≤ e.keyOff) :
    e.value t = e.sustain := by
  rw [value, ite_eq_right (by linarith [e.decay_pos] : ¬ t ≤ e.attack)]
  split
  next h =>
    have he := le_antisymm h hl
    simp [he, clip]
  next =>
    have h : 1 ≤ (e.keyOff + e.release - t) / e.release :=
      (le_div_iff₀ e.release_pos).mpr (by linarith)
    rw [clip, min_eq_left h, max_eq_right zero_le_one, mul_one]

theorem released (e : Envelope) {t : ℝ} (h : e.keyOff + e.release ≤ t) : e.value t = 0 := by
  have ht : e.attack + e.decay < t := by
    unfold keyOff at h
    linarith [e.hold_nonneg, e.release_pos]
  have hd := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) e.release_pos.le
  rw [value, ite_eq_right (by linarith [e.decay_pos] : ¬ t ≤ e.attack), ite_eq_right ht.not_ge,
    clip, max_eq_left ((min_le_right _ _).trans hd), mul_zero]

def riseTime (e : Envelope) : ℝ := 0.9 * e.attack - 0.1 * e.attack

theorem rise_features (e : Envelope) :
    e.value (0.1 * e.attack) = 0.1 ∧ e.value (0.9 * e.attack) = 0.9 ∧
    e.riseTime = 0.8 * e.attack := by
  refine ⟨e.attack_level ?_, e.attack_level ?_, ?_⟩
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · unfold riseTime
    ring

end Envelope

@[ext] structure Timbre where
  center : ℝ
  rise : ℝ
  bandShare : ℝ

/-- 质心与起音时间分别按参考频率和参考时长无量纲化。 -/
def describe (S : Spectrum) (e : Envelope) (refHz : Frequency) (refTime : {t : ℝ // 0 < t})
    (bandCenter : Frequency) (width : ℝ) : Timbre :=
  ⟨centroid S / refHz.val, e.riseTime / refTime.val, powerFraction S bandCenter width⟩

theorem pureTone_gain_invariant (f : Frequency) (a b : Amplitude) (e : Envelope)
    (r : Frequency) (τ : {t : ℝ // 0 < t}) (c : Frequency) (w : ℝ) :
    describe (pureTone (f, a)) e r τ c w = describe (pureTone (f, b)) e r τ c w := by
  simp only [describe, centroid_pureTone]
  simp only [powerFraction, bandPower, power, pureTone, Finset.sum_singleton, inBandPower]
  split <;> simp [a.2.ne', b.2.ne']

namespace Timbre

def distance (x y : Timbre) : ℝ :=
  |x.center - y.center| + |x.rise - y.rise| + |x.bandShare - y.bandShare|

theorem distance_nonneg (x y : Timbre) : 0 ≤ x.distance y := by
  unfold distance
  positivity

theorem distance_symm (x y : Timbre) : x.distance y = y.distance x := by
  unfold distance
  rw [abs_sub_comm x.center, abs_sub_comm x.rise, abs_sub_comm x.bandShare]

theorem distance_zero_iff (x y : Timbre) : x.distance y = 0 ↔ x = y := by
  unfold distance
  constructor
  · intro h
    have hc := abs_nonneg (x.center - y.center)
    have hr := abs_nonneg (x.rise - y.rise)
    have hb := abs_nonneg (x.bandShare - y.bandShare)
    apply Timbre.ext <;> apply sub_eq_zero.mp <;> apply abs_eq_zero.mp <;> linarith
  · rintro rfl
    simp

theorem distance_triangle (x y z : Timbre) : x.distance z ≤ x.distance y + y.distance z := by
  unfold distance
  linarith [abs_sub_le x.center y.center z.center, abs_sub_le x.rise y.rise z.rise,
    abs_sub_le x.bandShare y.bandShare z.bandShare]

end Timbre
end Musiclib.Sound
