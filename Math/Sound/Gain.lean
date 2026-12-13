import Math.Sound.Timbre

noncomputable section
open Musiclib.Core Musiclib.Acoustics
namespace Musiclib.Sound

def amplify (g : Amplitude) : Partial ↪ Partial where
  toFun p := (p.1, ⟨g.val * p.2.val, mul_pos g.2 p.2.2⟩)
  inj' := by
    intro p q h
    have he := congrArg (fun x : Partial ↦ x.1) h
    have ha := congrArg (fun x : Partial ↦ x.2.val) h
    exact Prod.ext he (Subtype.ext (mul_left_cancel₀ g.2.ne' ha))

def gain (g : Amplitude) (s : Spectrum) : Spectrum :=
  ⟨s.partials.map (amplify g), s.nonempty.map⟩

theorem power_gain (g : Amplitude) (s : Spectrum) : power (gain g s) = g.val ^ 2 * power s := by
  simp only [power, gain, Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ mul_pow g.val p.2.val 2

theorem bandPower_gain (g : Amplitude) (s : Spectrum) (f : Frequency) (w : ℝ) :
    bandPower (gain g s) f w = g.val ^ 2 * bandPower s f w := by
  simp only [bandPower, gain, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (if |p.1.val - f.val| ≤ w / 2 then (g.val * p.2.val) ^ 2 else 0) = _
  simp [inBandPower, mul_pow, mul_ite]

theorem fraction_gain (g : Amplitude) (s : Spectrum) (f : Frequency) (w : ℝ) :
    powerFraction (gain g s) f w = powerFraction s f w := by
  unfold powerFraction
  rw [bandPower_gain, power_gain, mul_div_mul_left _ _ (pow_ne_zero 2 g.2.ne')]

theorem weight_gain (g : Amplitude) (s : Spectrum) (p : Partial) :
    spectralWeight (gain g s) (amplify g p) = spectralWeight s p := by
  change (g.val * p.2.val) ^ 2 / power (gain g s) = p.2.val ^ 2 / power s
  rw [power_gain, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 g.2.ne')]

theorem centroid_gain (g : Amplitude) (s : Spectrum) : centroid (gain g s) = centroid s := by
  unfold centroid
  rw [show (gain g s).partials = s.partials.map (amplify g) from rfl, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (· * p.1.val) (weight_gain g s p)

def variance (s : Spectrum) : ℝ :=
  ∑ p ∈ s.partials, spectralWeight s p * (p.1.val - centroid s) ^ 2

def bandwidth (s : Spectrum) : ℝ := Real.sqrt (variance s)

theorem variance_gain (g : Amplitude) (s : Spectrum) : variance (gain g s) = variance s := by
  unfold variance
  rw [centroid_gain, show (gain g s).partials = s.partials.map (amplify g) from rfl,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (· * (p.1.val - centroid s) ^ 2) (weight_gain g s p)

theorem bandwidth_gain (g : Amplitude) (s : Spectrum) : bandwidth (gain g s) = bandwidth s :=
  congrArg Real.sqrt (variance_gain g s)

theorem variance_scale (r : Frequency) (s : Spectrum) :
    variance (scale r s) = r.val ^ 2 * variance s := by
  unfold variance spectralWeight
  rw [centroid_scale, power_scale, Finset.mul_sum]
  simp only [scale, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  change p.2.val ^ 2 / power s * (r.val * p.1.val - r.val * centroid s) ^ 2 = _
  ring

theorem bandwidth_scale (r : Frequency) (s : Spectrum) :
    bandwidth (scale r s) = r.val * bandwidth s := by
  unfold bandwidth
  rw [variance_scale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq r.2.le]

theorem descriptors_gain (g : Amplitude) (s : Spectrum) (e : Envelope) (f c : Frequency)
    (d : {t : ℝ // 0 < t}) (w : ℝ) :
    describe (gain g s) e f d c w = describe s e f d c w := by
  unfold describe
  rw [centroid_gain, fraction_gain]

namespace Envelope

def played (e : Envelope) (g : Amplitude) (onset t : ℝ) : ℝ := g.val * e.value (t - onset)

theorem played_shift (e : Envelope) (g : Amplitude) (a b t : ℝ) :
    e.played g (a + b) (t + b) = e.played g a t := by
  simp [played]

theorem played_peak (e : Envelope) (g : Amplitude) (a t : ℝ) :
    e.played g a t ≤ g.val ∧ e.played g a (a + e.attack) = g.val := by
  refine ⟨mul_le_of_le_one_right g.2.le (e.value_bounds _).2, ?_⟩
  simp [played, peak]

theorem played_attack (e : Envelope) (g : Amplitude) (a : ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : e.played g a (a + u * e.attack) / g.val = u := by
  rw [played, add_sub_cancel_left, e.attack_level hu, mul_div_cancel_left₀ _ g.2.ne']

theorem rise_invariant (e : Envelope) (g : Amplitude) (a : ℝ) :
    let lo := a + 0.1 * e.attack
    let hi := a + 0.9 * e.attack
    e.played g a lo / g.val = 0.1 ∧ e.played g a hi / g.val = 0.9 ∧ hi - lo = e.riseTime := by
  refine ⟨e.played_attack g a (by norm_num [Set.mem_Icc]),
    e.played_attack g a (by norm_num [Set.mem_Icc]), ?_⟩
  unfold riseTime
  ring

end Envelope
end Musiclib.Sound
