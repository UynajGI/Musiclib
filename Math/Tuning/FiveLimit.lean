import Math.Tuning.EqualTemperament
import Math.Rhythm.StandardPeriods
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

namespace Musiclib.Math.Tuning

abbrev Exponents := ℤ × ℤ × ℤ

def steps (a b c : ℤ) : Exponents →+ ℤ where
  toFun v := a * v.1 + b * v.2.1 + c * v.2.2
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring

theorem steps_image (a b c d : ℤ) :
    (∃ v, steps a b c v = d) ↔ (Int.gcd (Int.gcd a b) c : ℤ) ∣ d := by
  constructor
  · rintro ⟨⟨x, y, z⟩, rfl⟩
    have h := Int.gcd_dvd_left (Int.gcd a b) c
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left a b)) x)
      (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right a b)) y))
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) z)
  · rintro ⟨k, rfl⟩
    let m := Int.gcdA (Int.gcd a b) c * k
    refine ⟨(Int.gcdA a b * m, Int.gcdB a b * m, Int.gcdB (Int.gcd a b) c * k), ?_⟩
    change a * (Int.gcdA a b * m) + b * (Int.gcdB a b * m) +
      c * (Int.gcdB (Int.gcd a b) c * k) = _
    rw [Int.gcd_eq_gcd_ab (Int.gcd a b) c]
    conv_rhs => lhs; lhs; lhs; rw [Int.gcd_eq_gcd_ab]
    unfold m
    ring

theorem kernel_saturated {V : Type*} [AddCommGroup V] (f : V →+ ℤ) (v : V)
    {m : ℕ} (hm : 0 < m) : f (m • v) = 0 ↔ f v = 0 := by
  rw [map_nsmul, nsmul_eq_mul, mul_eq_zero]
  simp [hm.ne']

private theorem rank_sum {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module.Finite ℤ V]
    (f : V →ₗ[ℤ] W) : Module.finrank ℤ (LinearMap.range f) +
      Module.finrank ℤ (LinearMap.ker f) = Module.finrank ℤ V := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact (LinearMap.ker f).finrank_quotient_add_finrank

theorem temperament_kernel {ι κ : Type*} [Fintype ι] (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) :
    Module.Free ℤ (LinearMap.ker f) ∧
    Module.finrank ℤ (LinearMap.range f) + Module.finrank ℤ (LinearMap.ker f) = Fintype.card ι ∧
    ∀ (v : ι → ℤ) (m : ℕ), 0 < m → (m • v ∈ LinearMap.ker f ↔ v ∈ LinearMap.ker f) := by
  refine ⟨inferInstance, (rank_sum f).trans (Module.finrank_pi ℤ), ?_⟩
  intro v m hm
  rw [LinearMap.mem_ker, LinearMap.mem_ker, map_nsmul]
  constructor
  · intro h
    funext i
    have eq : (m : ℤ) * f v i = 0 := by simpa [nsmul_eq_mul] using congrFun h i
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hm.ne')
  · intro h
    rw [h, smul_zero]

theorem steps_kernel (a b c : ℤ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Module.Free ℤ (LinearMap.ker (steps a b c).toIntLinearMap) ∧
    Module.finrank ℤ (LinearMap.ker (steps a b c).toIntLinearMap) = 2 := by
  let f := (steps a b c).toIntLinearMap
  have nonzero : ∃ v, f v ≠ 0 := by
    rcases h with ha | hb | hc
    · exact ⟨(1, 0, 0), by simpa [f, steps] using ha⟩
    · exact ⟨(0, 1, 0), by simpa [f, steps] using hb⟩
    · exact ⟨(0, 0, 1), by simpa [f, steps] using hc⟩
  obtain ⟨v, hv⟩ := nonzero
  have pos : 0 < Module.finrank ℤ (LinearMap.range f) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨f v, ⟨v, rfl⟩⟩, fun e ↦ hv (congrArg Subtype.val e)⟩
  have upper := (LinearMap.range f).finrank_quotient_add_finrank
  rw [CommSemiring.finrank_self] at upper
  have total := rank_sum f
  rw [show Module.finrank ℤ Exponents = 3 by simp [Exponents]] at total
  refine ⟨inferInstance, ?_⟩
  change Module.finrank ℤ (LinearMap.ker f) = 2
  omega

theorem syntonic_steps (a b c : ℤ) : steps a b c (-4, 4, -1) = 0 ↔ 4 * b = 4 * a + c := by
  change a * -4 + b * 4 + c * -1 = 0 ↔ _
  omega

theorem syntonic_comparison :
    syntonicComma.val = (2 : ℚ) ^ (-4 : ℤ) * 3 ^ 4 * 5 ^ (-1 : ℤ) ∧
    steps 12 19 28 (-4, 4, -1) = 0 ∧ steps 53 84 123 (-4, 4, -1) = 1 := by
  norm_num [syntonicComma, steps]

def generated {n : ℕ} (start step : ZMod n) (k : ℕ) (i : Fin k) : ZMod n :=
  start + i.val • step

theorem generated_injective {n : ℕ} [NeZero n] (start step : ZMod n) (k : ℕ) :
    Function.Injective (generated start step k) ↔ k ≤ n / Nat.gcd step.val n := by
  have ord : addOrderOf step = n / Nat.gcd step.val n := by
    simpa [Nat.gcd_comm] using ZMod.addOrderOf_coe step.val (NeZero.ne n)
  rw [← ord]
  have pos := addOrderOf_pos step
  constructor
  · intro h
    by_contra! lt
    have eq := h (show generated start step k ⟨addOrderOf step, lt⟩ =
        generated start step k ⟨0, by omega⟩ by
      simp only [generated, addOrderOf_nsmul_eq_zero, zero_smul])
    exact pos.ne' (congrArg Fin.val eq)
  · intro hk i j h
    have bound (x y : Fin k) (hlt : x.val < y.val) (he : x.val • step = y.val • step) :
        False := by
      have d : addOrderOf step ∣ y.val - x.val := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero, sub_nsmul _ hlt.le, he, add_neg_cancel]
      have := Nat.le_of_dvd (by omega : 0 < y.val - x.val) d
      omega
    have he : i.val • step = j.val • step := add_left_cancel h
    exact Fin.ext (le_antisymm (le_of_not_gt (fun t ↦ bound j i t he.symm))
      (le_of_not_gt (fun t ↦ bound i j t he)))

theorem generated_examples :
    Function.Injective (generated (0 : ZMod 12) 7 12) ∧
    ¬ Function.Injective (generated (0 : ZMod 12) 4 4) := by
  rw [generated_injective, generated_injective]
  decide

end Musiclib.Math.Tuning
