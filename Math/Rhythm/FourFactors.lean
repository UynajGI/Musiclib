import Math.Rhythm.Slices

/-! # Exclusion at every order with at most four prime factors, counted with multiplicity -/

namespace Musiclib.Math.Rhythm.Vuza
open Finset Switching

theorem vuza_comm {n : ℕ} {A B : Finset (ZMod n)} (h : IsVuza A B) : IsVuza B A :=
  ⟨h.2.1,h.1,tiling_comm h.2.2.1,h.2.2.2.2,h.2.2.2.1⟩

/-- Removing a prime-index quotient reduces every complementary fibre to the same prime size.
Their common standard period lifts to the original complement. -/
theorem no_prime_fibres {n k r : ℕ} [NeZero n] {A B : Finset (ZMod n)} (hk : k.Prime)
    (hr : r.Prime) (d : k ∣ n) (hc : OneResidue A k d) (size : B.card = r*k) : ¬ IsVuza A B := by
  have hn := NeZero.ne n
  have ex : ∃ m, n = m*k := by obtain ⟨m,e⟩ := d; exact ⟨m,e.trans (Nat.mul_comm ..)⟩
  obtain ⟨m,rfl⟩ := ex
  haveI : NeZero m := ⟨fun e => hn (by simp [e])⟩
  haveI : NeZero k := ⟨hk.ne_zero⟩
  rintro ⟨ha,_,h,a,b⟩
  obtain ⟨c,hs⟩ := Fibre.constant_residue (card_pos.mp (show 0 < A.card by omega)) hc
  have sz (q : ZMod k) : (Fibre.slice B q).card = r :=
    Nat.eq_of_mul_eq_mul_right hk.pos ((Fibre.card_slice h hs q).trans size)
  have til (q : ZMod k) := Fibre.tiling h hs q
  have rd : r ∣ m := ⟨(Fibre.slice A c).card,by
    have e := card_mul (tiling_comm (til 0)); rw [sz] at e; exact e.symm⟩
  apply standard_period_ne_zero hr rd
  have eq := b _ (Fibre.period_of_slices fun q =>
    prime_factor_period (tiling_comm (til q)) hr (sz q) (Fibre.aperiodic_single hs a))
  simpa only [Layers.rem_embed,Layers.rem_zero] using congrArg (cyclicLayers m k).rem eq

private def pairSupport {a b : ℕ} (ha : a.Prime) (hb : b.Prime) : TwoPrimes (a*b) where
  p := a
  q := b
  primeP := ha
  primeQ := hb
  dividesP := dvd_mul_right ..
  dividesQ := dvd_mul_left ..
  exhaustive p hp d := (hp.dvd_mul.mp d).imp
    (Nat.prime_dvd_prime_iff_eq hp ha).mp (Nat.prime_dvd_prime_iff_eq hp hb).mp

private theorem remaining_prime {a b k : ℕ} (ha : a.Prime) (hb : b.Prime) (hk : k.Prime) (d : k ∣ a*b) :
    ∃ r, r.Prime ∧ a*b = r*k := by
  obtain h | h := (pairSupport ha hb).exhaustive _ hk d
  · change k = a at h
    exact ⟨b,hb,h ▸ Nat.mul_comm ..⟩
  · change k = b at h
    exact ⟨a,ha,h ▸ rfl⟩

private theorem two_by_two {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (asize : A.card = a*b) (bsize : B.card = c*d) : ¬ IsVuza A B := by
  intro v
  have sa : TwoPrimes A.card := asize ▸ pairSupport ha hb
  have sb : TwoPrimes B.card := bsize ▸ pairSupport hc hd
  obtain ⟨k,hk,db,dn,hs⟩ | ⟨k,hk,da,dn,hs⟩ := factor_in_prime_coset v.2.2.1 sa sb
  · obtain ⟨r,hr,e⟩ := remaining_prime hc hd hk (bsize ▸ db)
    exact no_prime_fibres hk hr dn hs (bsize.trans e) v
  · obtain ⟨r,hr,e⟩ := remaining_prime ha hb hk (asize ▸ da)
    exact no_prime_fibres hk hr dn hs (asize.trans e) (vuza_comm v)

private theorem two_factors {a : ℕ} (h : 1 < a) (hp : ¬ a.Prime) : 2 ≤ a.primeFactorsList.length ∧
    (a.primeFactorsList.length ≤ 2 → ∃ p q, p.Prime ∧ q.Prime ∧ a = p*q) := by
  have prod := Nat.prod_primeFactorsList (n := a) (by omega)
  have prime := fun p (d : p ∈ a.primeFactorsList) => Nat.prime_of_mem_primeFactorsList d
  cases e : a.primeFactorsList with
  | nil => simp [e] at prod; omega
  | cons p l =>
    cases l with
    | nil => have hh := prime p (by simp [e]); simp [e] at prod; exact False.elim (hp (prod ▸ hh))
    | cons q l =>
      constructor
      · simp
      · intro len
        have empty : l = [] := List.length_eq_zero_iff.mp (by simpa using len)
        subst l
        exact ⟨p,q,prime _ (by simp [e]),prime _ (by simp [e]),by simpa [e] using prod.symm⟩

/-- This bound is on the number of prime factors, and permits arbitrary primes and repetitions. -/
theorem not_vuza_four_factors {n : ℕ} [NeZero n] (hn : n.primeFactorsList.length ≤ 4)
    (A B : Finset (ZMod n)) : ¬ IsVuza A B := by
  intro v
  by_cases ha : A.card.Prime
  · exact not_vuza_prime_factor ha v
  by_cases hb : B.card.Prime
  · exact not_vuza_prime_factor hb (vuza_comm v)
  obtain ⟨al,af⟩ := two_factors v.1 ha
  obtain ⟨bl,bf⟩ := two_factors v.2.1 hb
  have an := v.1
  have bn := v.2.1
  have total := (Nat.perm_primeFactorsList_mul (a := A.card) (b := B.card) (by omega) (by omega)).length_eq
  rw [card_mul v.2.2.1,List.length_append] at total
  obtain ⟨p,q,hp,hq,ea⟩ := af (by omega)
  obtain ⟨r,s,hr,hs,eb⟩ := bf (by omega)
  exact two_by_two hp hq hr hs ea eb v

end Musiclib.Math.Rhythm.Vuza
