import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Frequencies, logarithmic coordinates and cents -/

namespace Musiclib.Core

/-- Positive numerical frequency in hertz. The multiplicative unit is 1 Hz. -/
abbrev Frequency := { hz : ℝ // 0 < hz }

/-- Natural-log pitch coordinate relative to 1 Hz. -/
abbrev LogPitch := ℝ

namespace Frequency

/-- Taking a logarithm turns frequency multiplication into addition of coordinates. -/
noncomputable def logEquiv : Frequency ≃* Multiplicative LogPitch where
  toFun f := Multiplicative.ofAdd (Real.log f.val)
  invFun p := ⟨Real.exp p.toAdd, Real.exp_pos _⟩
  left_inv f := Subtype.ext (Real.exp_log f.property)
  right_inv p := congrArg Multiplicative.ofAdd (Real.log_exp p.toAdd)
  map_mul' f g := congrArg Multiplicative.ofAdd (Real.log_mul f.property.ne' g.property.ne')

/-- Cents of a positive frequency ratio; one octave has frequency ratio two. -/
noncomputable def cents (ratio : Frequency) : ℝ := 1200 * Real.logb 2 ratio.val

theorem cents_mul (r s : Frequency) : cents (r * s) = cents r + cents s := by
  change 1200 * Real.logb 2 (r.val * s.val) = _
  rw [Real.logb_mul r.property.ne' s.property.ne', mul_add]
  rfl

/-- The directed interval from `source` to `target`, measured in cents. -/
noncomputable def centsBetween (source target : Frequency) : ℝ := cents (target / source)

def octaveRatio : Frequency := ⟨2, by norm_num⟩

@[simp] theorem cents_octave : cents octaveRatio = 1200 := by
  simp [cents, octaveRatio]

@[simp] theorem centsBetween_self (f : Frequency) : centsBetween f f = 0 := by
  simp [centsBetween, cents]

/-- Doubling any source frequency gives an ascending interval of 1200 cents. -/
@[simp] theorem centsBetween_double (f : Frequency) :
    centsBetween f (octaveRatio * f) = 1200 := by simp [centsBetween]

theorem centsBetween_trans (a b c : Frequency) :
    centsBetween a c = centsBetween a b + centsBetween b c := by
  unfold centsBetween
  rw [← cents_mul, div_mul_div_cancel']

end Frequency
end Musiclib.Core
