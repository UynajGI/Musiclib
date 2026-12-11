import Math.Rhythm.GoodOrders

/-! # Exhaustive arithmetic reduction to the six good shapes or two coprime composite blocks -/

namespace Musiclib.Math.Rhythm.Vuza

/-- Each block is a product of two primes. All unused factors go in `k > 1`. -/
def CompositeBlocks (n : ℕ) : Prop := ∃ a b c d k : ℕ,
  a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ (a*b).Coprime (c*d) ∧ 1 < k ∧ n = a*b*(c*d)*k

private theorem coprime_products {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (a*b).Coprime (c*d) := by
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  exact ⟨⟨ha.coprime_iff_not_dvd.mpr (fun h => hac ((Nat.prime_dvd_prime_iff_eq ha hc).mp h)),
    hb.coprime_iff_not_dvd.mpr (fun h => hbc ((Nat.prime_dvd_prime_iff_eq hb hc).mp h))⟩,
    ⟨ha.coprime_iff_not_dvd.mpr (fun h => had ((Nat.prime_dvd_prime_iff_eq ha hd).mp h)),
    hb.coprime_iff_not_dvd.mpr (fun h => hbd ((Nat.prime_dvd_prime_iff_eq hb hd).mp h))⟩⟩

private theorem blocks_mul {n : ℕ} (h : CompositeBlocks n) (m : ℕ) (hm : 0 < m) : CompositeBlocks (m*n) := by
  obtain ⟨a,b,c,d,k,ha,hb,hc,hd,hs,hk,rfl⟩ := h
  exact ⟨a,b,c,d,m*k,ha,hb,hc,hd,hs,lt_of_lt_of_le hk (Nat.le_mul_of_pos_left k hm), by ac_rfl⟩

private theorem good_mul {n s : ℕ} (h : GoodShape n) (hs : s.Prime) :
    GoodShape (s*n) ∨ CompositeBlocks (s*n) := by
  cases h with
  | @primePower p hp a =>
    by_cases e : p = s
    · subst s; left; simpa [pow_succ, mul_comm] using GoodShape.primePower hp (a+1)
    · exact Or.inl (by simpa [mul_comm] using GoodShape.twoPrimes hp hs e a)
  | @twoPrimes p q hp hq hpq a =>
    by_cases e : s = p
    · subst s; left; simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using GoodShape.twoPrimes hp hq hpq (a+1)
    by_cases e' : s = q
    · subst s
      match a with
      | 0 => left; simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using GoodShape.twoPrimes hq hp hpq.symm 1
      | 1 => left; simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using GoodShape.twoSquares hp hq hpq
      | a+2 => right; exact ⟨p,p,q,q,p^(a+1),hp,hp,hq,hq,coprime_products hp hp hq hq hpq hpq hpq hpq,
          Nat.one_lt_pow (by omega) hp.one_lt, by ring⟩
    match a with
    | 0 => left; simpa [mul_comm, mul_left_comm, mul_assoc] using GoodShape.threePrimes hp hq hs hpq (Ne.symm e) (Ne.symm e')
    | 1 => left; simpa [mul_comm, mul_left_comm, mul_assoc] using GoodShape.squareTwoPrimes hp hq hs hpq (Ne.symm e) (Ne.symm e')
    | a+2 => right; exact ⟨p,p,q,s,p^(a+1),hp,hp,hq,hs,coprime_products hp hp hq hs hpq (Ne.symm e) hpq (Ne.symm e),
        Nat.one_lt_pow (by omega) hp.one_lt, by ring⟩
  | @twoSquares p q hp hq hpq =>
    right; exact ⟨p,p,q,q,s,hp,hp,hq,hq,coprime_products hp hp hq hq hpq hpq hpq hpq,hs.one_lt, by ring⟩
  | @threePrimes p q r hp hq hr hpq hpr hqr =>
    by_cases e : s = p
    · subst s; left; simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using GoodShape.squareTwoPrimes hp hq hr hpq hpr hqr
    by_cases e' : s = q
    · subst s; left; simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using GoodShape.squareTwoPrimes hq hp hr hpq.symm hqr hpr
    by_cases e'' : s = r
    · subst s; left; simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using GoodShape.squareTwoPrimes hr hp hq hpr.symm hqr.symm hpq
    left; simpa [mul_assoc, mul_comm, mul_left_comm] using GoodShape.fourPrimes hp hq hr hs hpq hpr (Ne.symm e) hqr (Ne.symm e') (Ne.symm e'')
  | @squareTwoPrimes p q r hp hq hr hpq hpr _ =>
    right; exact ⟨p,p,q,r,s,hp,hp,hq,hr,coprime_products hp hp hq hr hpq hpr hpq hpr,hs.one_lt, by ring⟩
  | @fourPrimes p q r t hp hq hr ht _ hpr hpt hqr hqt _ =>
    right; exact ⟨p,q,r,t,s,hp,hq,hr,ht,coprime_products hp hq hr ht hpr hpt hqr hqt,hs.one_lt, by ac_rfl⟩

/-- For every nontrivial order, repeated prime multiplication either preserves one of the
six shapes or leaves two coprime composite blocks and a nontrivial extra factor. -/
theorem goodShape_or_blocks (n : ℕ) (hn : 1 < n) : GoodShape n ∨ CompositeBlocks n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p m hp ih =>
    by_cases hm : m = 1
    · subst m; left; simpa using GoodShape.primePower hp 0
    have hm' : 1 < m := by rcases m with _ | m <;> simp_all <;> omega
    obtain hg | hb := ih hm'
    · exact good_mul hg hp
    · exact Or.inr (blocks_mul hb p hp.pos)

end Musiclib.Math.Rhythm.Vuza
