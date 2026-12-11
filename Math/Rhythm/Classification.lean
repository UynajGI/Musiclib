import Math.Rhythm.Mixed

/-! # The complete classification of positive cyclic Vuza orders -/

namespace Musiclib.Math.Rhythm.Vuza

private theorem length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (A B : Finset (ZMod (p*q*r))) : ¬ IsVuza A B := by
  haveI : NeZero (p*q*r) := ⟨mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  apply not_vuza_four_factors
  simp [length_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero,Nat.primeFactorsList_prime,hp,hq,hr]

private theorem four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (A B : Finset (ZMod (p*q*r*s))) : ¬ IsVuza A B := by
  haveI : NeZero (p*q*r*s) := ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero⟩
  apply not_vuza_four_factors
  simp [length_mul,hp.ne_zero,hq.ne_zero,hr.ne_zero,hs.ne_zero,Nat.primeFactorsList_prime,hp,hq,hr,hs]

/-- Every one of the six good shapes excludes a tiling with two nontrivial aperiodic factors. -/
theorem not_vuza_of_goodShape {n : ℕ} (h : GoodShape n) (A B : Finset (ZMod n)) : ¬ IsVuza A B := by
  cases h with
  | primePower hp a => exact not_vuza_primePower _ a hp A B
  | twoPrimes hp hq ne a => exact not_vuza_mixed _ _ a hp hq ne A B
  | @twoSquares p q hp hq _ =>
    have e : p^2*q^2 = p*p*q*q := by ring
    revert A B; rw [e]; exact four hp hp hq hq
  | threePrimes hp hq hr _ _ _ => exact three hp hq hr A B
  | @squareTwoPrimes p q r hp hq hr _ _ _ =>
    revert A B; rw [pow_two]; exact four hp hp hq hr
  | fourPrimes hp hq hr hs _ _ _ _ _ _ => exact four hp hq hr hs A B

/-- For every order greater than one, a cyclic canon with two nontrivial aperiodic factors
exists if and only if the order is outside the six arithmetic shapes. -/
theorem exists_vuza_iff_not_goodShape {n : ℕ} (hn : 1 < n) :
    (∃ A B : Finset (ZMod n), IsVuza A B) ↔ ¬ GoodShape n := by
  constructor
  · rintro ⟨A,B,h⟩ shape
    exact not_vuza_of_goodShape shape A B h
  · exact exists_vuza_of_not_goodShape hn

/-- At precisely the six good shapes, every tiling has a factor with a nonzero period. -/
theorem goodShape_iff_periodic_factor {n : ℕ} (hn : 1 < n) :
    GoodShape n ↔ ∀ A B : Finset (ZMod n), Tiling A B →
      ∃ t : ZMod n, t ≠ 0 ∧ (t ∈ periods A ∨ t ∈ periods B) := by
  classical
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro shape A B til
    by_contra h
    have zero (t : ZMod n) (ht : t ∈ periods A ∨ t ∈ periods B) : t = 0 := by
      by_contra ne
      exact h ⟨t, ne, ht⟩
    have ha : Aperiodic A := fun t ht ↦ zero t (.inl ht)
    have hb : Aperiodic B := fun t ht ↦ zero t (.inr ht)
    have card := card_mul til
    exact not_vuza_of_goodShape shape A B ⟨large_factors hn card hb,
      large_factors hn ((Nat.mul_comm ..).trans card) ha, til, ha, hb⟩
  · intro periodic
    by_contra outside
    obtain ⟨A, B, _, _, til, ha, hb⟩ := (exists_vuza_iff_not_goodShape hn).mpr outside
    obtain ⟨t, ne, ht⟩ := periodic A B til
    exact ne (ht.elim (ha t) (hb t))

end Musiclib.Math.Rhythm.Vuza
