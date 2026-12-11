import Math.Rhythm.Dilation
import Mathlib.Tactic.LinearCombination

/-! # Periodicity at prime-power orders by separation of cyclic difference classes -/

namespace Musiclib.Math.Rhythm.Vuza
open Finset

/-- The six arithmetic shapes in the cyclic good-order classification. The displayed primes
are distinct and the variable exponent is positive. -/
inductive GoodShape : ℕ → Prop where
  | primePower {p : ℕ} (hp : p.Prime) (a : ℕ) : GoodShape (p^(a+1))
  | twoPrimes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a : ℕ) : GoodShape (p^(a+1)*q)
  | twoSquares {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : GoodShape (p^2*q^2)
  | threePrimes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : GoodShape (p*q*r)
  | squareTwoPrimes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : GoodShape (p^2*q*r)
  | fourPrimes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
      (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
      GoodShape (p*q*r*s)

/-- Order one is excluded by the cardinality requirement even for the trivial tiling. -/
theorem not_vuza_one (A B : Finset (ZMod 1)) : ¬ IsVuza A B := by
  intro h
  have hc : A.card ≤ 1 := by simpa using A.card_le_univ
  exact (not_lt_of_ge hc) h.1

private theorem period_of_closed {n : ℕ} (S : Finset (ZMod n)) (t : ZMod n)
    (h : ∀ x ∈ S, x+t ∈ S) : t ∈ periods S := by
  have hs : S.image (·+t) ⊆ S := by
    intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact h x hx
  have he := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ (add_left_injective t)])
  intro x
  constructor
  · intro hx
    rw [← he] at hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp hx
    exact (add_right_cancel eq) ▸ hy
  · exact h x

private theorem tilingStep {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (t : ZMod n) (gcd_step : ∀ x y : ZMod n, x ≠ 0 → y ≠ 0 → x = y+t →
      x.val.gcd n = y.val.gcd n) (a : A) (b : B) : a.val+t ∈ A ∨ b.val+t ∈ B := by
  obtain ⟨⟨a', b'⟩, he⟩ := h.2 (a.val+b.val+t)
  change a'.val+b'.val = a.val+b.val+t at he
  by_cases ha : a' = a
  · subst a'; right
    have hb : b.val+t = b'.val := by rw [add_assoc] at he; exact (add_left_cancel he).symm
    exact hb ▸ b'.property
  by_cases hb : b' = b
  · subst b'; left
    have ha' : a.val+t = a'.val := by
      apply add_right_cancel (b := b.val)
      linear_combination -he
    exact ha' ▸ a'.property
  exfalso
  apply difference_gcd_ne h a' a b b' ha
  apply gcd_step
  · exact sub_ne_zero.mpr (fun hh => ha (Subtype.ext hh))
  · exact sub_ne_zero.mpr (fun hh => hb (Subtype.ext hh.symm))
  · linear_combination he

/-- If moving by `t` cannot change a nonzero difference's gcd class, a tiling has a periodic factor. -/
theorem periodic_of_gcd_step {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (t : ZMod n) (step : ∀ x y : ZMod n, x ≠ 0 → y ≠ 0 → x = y+t → x.val.gcd n = y.val.gcd n) :
    t ∈ periods A ∨ t ∈ periods B := by
  by_cases ha : ∀ a ∈ A, a+t ∈ A
  · exact Or.inl (period_of_closed _ _ ha)
  · push_neg at ha
    obtain ⟨a, hin, hout⟩ := ha
    exact Or.inr (period_of_closed _ _ (fun b hb => (tilingStep h t step ⟨a, hin⟩ ⟨b, hb⟩).resolve_left hout))

private theorem primePower_gcd_dvd {p k : ℕ} (hp : p.Prime) {x : ℕ} (hx : 0 < x)
    (hlt : x < p^(k+1)) : x.gcd (p^(k+1)) ∣ p^k := by
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right x (p^(k+1)))
  rw [he]
  apply pow_dvd_pow _
  by_contra! h
  have eq : j = k+1 := by omega
  have hd := Nat.gcd_dvd_left x (p^(k+1))
  rw [he,eq] at hd
  exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hx hd)

/-- At every prime power, the order-`p` subgroup supplies a period for at least one factor. -/
theorem periodic_primePower (p k : ℕ) (hp : p.Prime) (A B : Finset (ZMod (p^(k+1)))) (h : Tiling A B) :
    (p^k : ZMod (p^(k+1))) ∈ periods A ∨ (p^k : ZMod (p^(k+1))) ∈ periods B := by
  haveI : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply periodic_of_gcd_step h
  intro x y hx hy he
  have small := Nat.pow_lt_pow_right hp.one_lt (show k < k+1 by omega)
  have hv : ((p^k : ℕ) : ZMod (p^(k+1))).val = p^k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt small]
  have hm : x.val ≡ y.val + p^k [MOD p^(k+1)] := by
    rw [he, ← Nat.cast_pow, ZMod.val_add, hv]
    exact Nat.mod_modEq _ _
  have dx := primePower_gcd_dvd hp (x := x.val) (by simpa using hx) x.val_lt
  have dy := primePower_gcd_dvd hp (x := y.val) (by simpa using hy) y.val_lt
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    exact (Nat.dvd_add_iff_left dx).mpr ((hm.dvd_iff (Nat.gcd_dvd_right ..)).mp (Nat.gcd_dvd_left ..))
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    exact (hm.dvd_iff (Nat.gcd_dvd_right ..)).mpr (Nat.dvd_add (Nat.gcd_dvd_left ..) dy)

theorem not_vuza_primePower (p k : ℕ) (hp : p.Prime) (A B : Finset (ZMod (p^(k+1)))) : ¬ IsVuza A B := by
  intro h
  have neq : (p^k : ZMod (p^(k+1))) ≠ 0 := by
    rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt (by omega))
  obtain ha | hb := periodic_primePower p k hp A B h.2.2.1
  · exact neq (h.2.2.2.1 _ ha)
  · exact neq (h.2.2.2.2 _ hb)

end Musiclib.Math.Rhythm.Vuza
