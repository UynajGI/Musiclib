import Math.Rhythm.Uniform
import Math.Rhythm.FourFactors

/-! # Periodic factorization at order `p^a q` for arbitrarily large exponents -/

namespace Musiclib.Math.Rhythm.Vuza
open Finset Switching

private theorem primes_of_mixed {p q r a : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (d : r ∣ p^a*q) : r = p ∨ r = q :=
  (hr.dvd_mul.mp d).imp (fun h => (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h))
    (Nat.prime_dvd_prime_iff_eq hr hq).mp

private theorem supports {m p q : ℕ} (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (all : ∀ r, r.Prime → r ∣ m → r = p ∨ r = q) : Nonempty (TwoPrimes m) := by
  by_cases dp : p ∣ m
  · by_cases dq : q ∣ m
    · exact ⟨⟨p,q,hp,hq,dp,dq,all⟩⟩
    · exact ⟨⟨p,p,hp,hp,dp,dp,fun r hr hd => Or.inl ((all r hr hd).resolve_right (fun e => dq (e ▸ hd)))⟩⟩
  · obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    have single {r} (hr : r.Prime) (hd : r ∣ m) := (all r hr hd).resolve_left (fun e => dp (e ▸ hd))
    have dq := single hr dr ▸ dr
    exact ⟨⟨q,q,hq,hq,dq,dq,fun _ hr hd => Or.inl (single hr hd)⟩⟩

private theorem step_from_slice {m k : ℕ} [NeZero m] [NeZero k] {B : Finset (ZMod (m*k))}
    (i : ZMod k) {t : ZMod m} (hne : (Fibre.slice B i).Nonempty) (ht : t ∈ periods (Fibre.slice B i)) :
    HasStep B ((cyclicLayers m k).embed t) := by
  obtain ⟨z,hz⟩ := hne
  refine ⟨Fibre.point i z,Fibre.mem_slice.mp hz,?_⟩
  simpa only [Fibre.mem_slice,Fibre.point,map_add,← add_assoc] using (ht z).mpr hz

private theorem uniform_slices {m k p q : ℕ} [NeZero m] [NeZero k] (hm : 1 < m)
    (hp : p.Prime) (hq : q.Prime) (dp : p ∣ m) (dq : q ∣ m)
    (all : ∀ r, r.Prime → r ∣ m → r = p ∨ r = q) (small : ∀ C E : Finset (ZMod m), ¬ IsVuza C E)
    {A B : Finset (ZMod (m*k))} (v : IsVuza A B) {c : ZMod k}
    (hc : ∀ x ∈ A, (cyclicLayers m k).proj x = c)
    (forbid : q ∣ B.card → ¬ HasStep B (((m*k/p : ℕ)) : ZMod (m*k))) : False := by
  classical
  let r := if q ∣ B.card then q else p
  have prime : r.Prime := by dsimp [r]; split <;> assumption
  have divides : r ∣ m := by dsimp [r]; split <;> assumption
  have til := v.2.2.1
  have aper := Fibre.aperiodic_single hc v.2.2.2.1
  have per (i : ZMod k) : ((m/r : ℕ) : ZMod m) ∈ periods (Fibre.slice B i) := by
    have sub := Fibre.tiling til hc i
    have eq := card_mul sub
    have nonempty : (Fibre.slice B i).Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (eq ▸ NeZero.pos m))
    have periodic : ¬ Aperiodic (Fibre.slice B i) := by
      intro b
      exact small _ _ ⟨large_factors hm eq b,large_factors hm ((Nat.mul_comm ..).trans eq) aper,sub,aper,b⟩
    obtain ⟨s,hs,sm,sc,st⟩ := exists_standard_period periodic
    have sr : s = r := by
      dsimp [r]
      split
      next hqB =>
        apply (all s hs sm).resolve_left
        rintro rfl
        apply forbid hqB
        rw [← embed_standard hp dp]
        exact step_from_slice i nonempty st
      next hqB =>
        apply (all s hs sm).resolve_right
        rintro rfl
        apply hqB
        exact sc.trans ⟨k,(Fibre.card_slice til hc i).symm⟩
    exact sr ▸ st
  exact standard_period_ne_zero prime divides (by
    simpa only [Layers.rem_embed,Layers.rem_zero] using
      congrArg (cyclicLayers m k).rem (v.2.2.2.2 _ (Fibre.period_of_slices per)))

private theorem mixed_coset {n p q a k : ℕ} (en : n = p^(a+2)*q) (hp : p.Prime) (hq : q.Prime)
    (pq : p ≠ q) (hk : k.Prime) (d : k ∣ n) {A B : Finset (ZMod n)} (v : IsVuza A B)
    (hc : OneResidue A k d) (small : ∀ C E : Finset (ZMod (p^(a+1)*q)), ¬ IsVuza C E) : False := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have pos := v.1
  obtain ek | ek := primes_of_mixed hp hq hk (en ▸ d)
  · subst k
    have forbid : q ∣ B.card → ¬ HasStep B (((n/p : ℕ)) : ZMod n) := by
      intro hd
      subst n
      obtain ⟨b,hb⟩ := hd
      have cc : (A.card*b)*q = p^(a+2)*q := calc
        A.card*b*q = A.card*B.card := by rw [hb]; ac_rfl
        _ = _ := card_mul v.2.2.1
      have ee := Nat.eq_of_mul_eq_mul_right hq.pos cc
      have cop : q.Coprime A.card := hq.coprime_iff_not_dvd.mpr (fun x =>
        pq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (ee ▸ x.trans (dvd_mul_right ..)))).symm)
      exact no_step_of_coprime_size p q (a+1) hp hq v.2.2.1 cop v.2.2.2.2
    have eq : n = (p^(a+1)*q)*p := en.trans (by rw [pow_succ p (a+1)]; ac_rfl)
    clear en
    subst n
    obtain ⟨c,cs⟩ := Fibre.constant_residue (card_pos.mp (show 0 < A.card by omega)) hc
    have dp : p ∣ p^(a+1)*q := (dvd_pow_self _ (by omega : a+1 ≠ 0)).trans (dvd_mul_right ..)
    exact uniform_slices (hq.one_lt.trans_le (Nat.le_mul_of_pos_left q (pow_pos hp.pos (a+1)))) hp hq dp
      (dvd_mul_left ..) (fun _ hr hd => primes_of_mixed hp hq hr hd) small v cs forbid
  · subst k
    subst n
    obtain ⟨c,cs⟩ := Fibre.constant_residue (card_pos.mp (show 0 < A.card by omega)) hc
    have dp : p ∣ p^(a+2)*q := (dvd_pow_self _ (by omega : a+2 ≠ 0)).trans (dvd_mul_right ..)
    exact standard_period_ne_zero hp dp (v.2.2.2.1 _ (primePower_slices p q (a+1) hp v.2.2.1 cs v.2.2.2.2))

/-- Every tiling at `p^(a+1) q` has a periodic factor, for all distinct primes and exponents. -/
theorem not_vuza_mixed (p q a : ℕ) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (A B : Finset (ZMod (p^(a+1)*q))) : ¬ IsVuza A B := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  induction a with
  | zero =>
    apply not_vuza_four_factors
    simpa [Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq] using
      (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq.le.trans (by simp [Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq])
  | succ a ih =>
    intro v
    have card := card_mul v.2.2.1
    obtain ⟨sa⟩ := supports v.1 hp hq (fun _ hr hd => primes_of_mixed hp hq hr (hd.trans ⟨B.card,card.symm⟩))
    obtain ⟨sb⟩ := supports v.2.1 hp hq (fun _ hr hd => primes_of_mixed hp hq hr (hd.trans ⟨A.card,card.symm.trans (Nat.mul_comm ..)⟩))
    obtain ⟨k,hk,_,d,hs⟩ | ⟨k,hk,_,d,hs⟩ := factor_in_prime_coset v.2.2.1 sa sb
    · exact mixed_coset rfl hp hq pq hk d v hs ih
    · exact mixed_coset rfl hp hq pq hk d (vuza_comm v) hs ih

end Musiclib.Math.Rhythm.Vuza
