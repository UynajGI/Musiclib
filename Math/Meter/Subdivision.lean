import Math.Meter.Grid
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

namespace Musiclib.Meter.Subdivision
open Musiclib.Core

def divisions : List TimePoint → ℕ
  | [] => 1
  | q :: qs => Nat.lcm q.den (divisions qs)

theorem positive (qs : List TimePoint) : 0 < divisions qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih => exact Nat.lcm_pos q.pos ih

def integral (k : ℕ) (q : TimePoint) := ∃ z : ℤ, q * (k : ℚ) = z

theorem integral_iff {k : ℕ} (hk : 0 < k) (q : TimePoint) : integral k q ↔ q.den ∣ k := by
  constructor
  · rintro ⟨z,h⟩
    have eq := (eq_div_iff (by exact_mod_cast hk.ne' : (k : ℚ) ≠ 0)).mpr h
    have d := Rat.den_dvd z k
    rw [Rat.divInt_eq_div,Int.cast_natCast,← eq] at d
    exact_mod_cast d
  rintro ⟨n,rfl⟩
  refine ⟨q.num * n,?_⟩
  have eq := (eq_div_iff (by exact_mod_cast q.den_nz : (q.den : ℚ) ≠ 0)).mp q.num_div_den.symm
  rw [Nat.cast_mul,← mul_assoc,eq,Int.cast_mul,Int.cast_natCast]

theorem valid_iff (qs : List TimePoint) {k : ℕ} (hk : 0 < k) :
    (∀ q ∈ qs, integral k q) ↔ divisions qs ∣ k := by
  induction qs with
  | nil => simp [divisions]
  | cons q qs ih =>
    rw [List.forall_mem_cons,integral_iff hk,ih,divisions]
    exact ⟨fun h ↦ Nat.lcm_dvd h.1 h.2,
      fun h ↦ ⟨(Nat.dvd_lcm_left _ _).trans h,(Nat.dvd_lcm_right _ _).trans h⟩⟩

theorem least (qs : List TimePoint) :
    IsLeast {k : ℕ | 0 < k ∧ ∀ q ∈ qs, integral k q} (divisions qs) := by
  refine ⟨⟨positive qs,(valid_iff qs (positive qs)).mpr dvd_rfl⟩,?_⟩
  exact fun _ h ↦ Nat.le_of_dvd h.1 ((valid_iff qs h.1).mp h.2)

def multiple (u q : TimePoint) := ∃ z : ℤ, q = z * u

theorem scaled (t : TimePoint) (ht : 0 < t) (qs : List TimePoint) {k : ℕ} (hk : 0 < k) :
    (∀ q ∈ qs, multiple (t / k) q) ↔ divisions (qs.map (· / t)) ∣ k := by
  have kn : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← valid_iff _ hk,List.forall_mem_map]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  apply exists_congr
  intro z
  rw [← mul_div_assoc,eq_div_iff kn,div_mul_eq_mul_div,div_eq_iff ht.ne']

theorem greatest (qs : List TimePoint) (t : TimePoint) (ht : 0 < t) (mem : t ∈ qs) :
    IsGreatest {u : TimePoint | 0 < u ∧ ∀ q ∈ qs, multiple u q}
      (t / divisions (qs.map (· / t))) := by
  have pos := positive (qs.map (· / t))
  have pd : (0 : ℚ) < divisions (qs.map (· / t)) := by exact_mod_cast pos
  refine ⟨⟨div_pos ht pd,(scaled t ht qs pos).mpr dvd_rfl⟩,?_⟩
  rintro u ⟨hu,ha⟩
  obtain ⟨z,hz⟩ := ha t mem
  have pz : (0 : ℚ) < z := pos_of_mul_pos_left (hz ▸ ht) hu.le
  have h : 0 < z := by exact_mod_cast pz
  have kp : 0 < z.toNat := by omega
  have cast : (z.toNat : ℚ) = z := by exact_mod_cast Int.toNat_of_nonneg h.le
  have eq : u = t / z.toNat := by
    rw [cast,eq_div_iff pz.ne',mul_comm,hz]
  rw [eq] at ha ⊢
  have bound := Nat.le_of_dvd kp ((scaled t ht qs kp).mp ha)
  exact div_le_div_of_nonneg_left ht.le pd (by exact_mod_cast bound)

theorem examples : divisions [-1/2,1/3,3/4] = 12 ∧ divisions [2/3,4/3] = 3 ∧
    IsGreatest {u : TimePoint | 0 < u ∧ ∀ q ∈ [2/3,4/3], multiple u q} (2/3) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have h := greatest [2/3,4/3] (2/3) (by norm_num) (by simp)
  have eq : (2/3 : TimePoint) / divisions (([2/3,4/3] : List ℚ).map (· / (2/3))) = 2/3 := by
    decide +kernel
  rw [eq] at h
  exact h

end Musiclib.Meter.Subdivision
