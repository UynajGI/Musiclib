import Math.Rhythm.Slices

/-! # Canonical prime-order translations in a periodic cyclic set -/

namespace Musiclib.Math.Rhythm.Vuza
open Finset Switching

/-- Translation permutes the entries, so summing them gives `|S| • t = 0`. -/
theorem card_smul_period {n : ℕ} {S : Finset (ZMod n)} {t : ZMod n} (ht : t ∈ periods S) :
    S.card • t = 0 := by
  classical
  have eq : S.image (·+t) = S := by
    ext y
    constructor
    · intro hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact (ht x).mpr hx
    · intro hy; exact mem_image.mpr ⟨y-t,(ht (y-t)).mp (by simpa using hy),by simp⟩
  have e := congrArg (fun U : Finset (ZMod n) => ∑ x ∈ U, x) eq
  change (∑ x ∈ S.image (·+t), x) = ∑ x ∈ S, x at e
  rw [sum_image (fun _ _ _ _ h => add_right_cancel h),sum_add_distrib,sum_const] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

/-- The prime order of a canonical period divides both the ambient order and the set size. -/
theorem exists_standard_period {n : ℕ} [NeZero n] {S : Finset (ZMod n)} (h : ¬ Aperiodic S) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r ∣ S.card ∧ ((n/r : ℕ) : ZMod n) ∈ periods S := by
  change ¬ ∀ t ∈ periods S, t = 0 at h
  push Not at h
  obtain ⟨t,ht,ne⟩ := h
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (n := addOrderOf t)
    (fun e => ne (AddMonoid.addOrderOf_eq_one_iff.mp e))
  have rc := rd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (card_smul_period ht))
  have og : addOrderOf t = n / t.val.gcd n := by
    simpa [Nat.gcd_comm] using ZMod.addOrderOf_coe t.val (NeZero.ne n)
  let g := t.val.gcd n
  have ng : n = addOrderOf t * g := by rw [og,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  obtain ⟨l,hl⟩ := rd
  have ef : n = r*(l*g) := ng.trans (by rw [hl,Nat.mul_assoc])
  have gg : (g : ZMod n) ∈ periods S := by
    obtain ⟨u,v,bez⟩ : ∃ u v : ℤ, (g : ℤ) = t.val * u + n*v := ⟨_,_,Nat.gcd_eq_gcd_ab ..⟩
    have z := congrArg (fun a : ℤ => (a : ZMod n)) bez
    push_cast at z
    have eg : (g : ZMod n) = u • t := by simpa [zsmul_eq_mul,mul_comm] using z
    exact eg ▸ (periods S).zsmul_mem ht u
  refine ⟨r,hr,⟨l*g,ef⟩,rc,?_⟩
  have eq : n/r = l*g := by conv_lhs => rw [ef,Nat.mul_div_cancel_left _ hr.pos]
  rw [eq,Nat.cast_mul,← nsmul_eq_mul]
  exact (periods S).nsmul_mem gg l

/-- Embedding a subgroup of index `k` takes the standard order-`r` translation to the same
standard translation in the ambient group. -/
theorem embed_standard {m k r : ℕ} [NeZero m] [NeZero k] (hr : r.Prime) (d : r ∣ m) :
    (cyclicLayers m k).embed ((m/r : ℕ) : ZMod m) = ((m*k/r : ℕ) : ZMod (m*k)) := by
  have lt := Nat.div_lt_self (NeZero.pos m) hr.one_lt
  change (↑(((m/r : ℕ) : ZMod m).val * k) : ZMod (m*k)) = _
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
  congr 1
  obtain ⟨l,hl⟩ := d
  rw [hl,Nat.mul_div_cancel_left _ hr.pos,Nat.mul_assoc,Nat.mul_div_cancel_left _ hr.pos]

end Musiclib.Math.Rhythm.Vuza
