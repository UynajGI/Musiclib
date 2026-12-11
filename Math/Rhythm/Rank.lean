import Math.Rhythm.DeBruijn

/-! # A coset restriction for cyclic factors whose sizes involve at most two primes -/

namespace Musiclib.Math.Rhythm.Vuza

private theorem swap_bijective {A B G : Type*} [AddCommGroup G] (f : A → G) (g : B → G)
    (h : Function.Bijective fun t : A × B => f t.1 + g t.2) :
    Function.Bijective fun t : B × A => g t.1 + f t.2 := by
  have hs : Function.Bijective (fun t : B × A => f t.2 + g t.1) := h.comp (Equiv.prodComm B A).bijective
  simpa only [add_comm] using hs

theorem tiling_comm {n : ℕ} {A B : Finset (ZMod n)} (h : Tiling A B) : Tiling B A :=
  swap_bijective _ _ h

/-- Independently dilating by the other factor's difference would identify two distinct pairs. -/
theorem crossed_differences {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (a a' : A) (b b' : B) (ha : a ≠ a') (hb : b ≠ b') :
    ¬ ((a.val-a'.val).val.Coprime B.card ∧ (b.val-b'.val).val.Coprime A.card) := by
  rintro ⟨ca,cb⟩
  let da := (a.val-a'.val).val
  let db := (b.val-b'.val).val
  have posa : 0 < da := ZMod.val_pos.mpr (sub_ne_zero.mpr (fun e => ha (Subtype.ext e)))
  have posb : 0 < db := ZMod.val_pos.mpr (sub_ne_zero.mpr (fun e => hb (Subtype.ext e)))
  have first := coprime_dilation (fun x : A => x.val) (fun y : B => y.val) h db posb (by simpa using cb)
  have both := coprime_dilation (fun y : B => y.val) (fun x : A => db • x.val)
    (swap_bijective (fun x : A => db • x.val) (fun y : B => y.val) first) da posa (by simpa using ca)
  have eq : da • b'.val + db • a.val = da • b.val + db • a'.val := by
    simp only [nsmul_eq_mul,da,db,ZMod.natCast_zmod_val]; ring
  exact ha (congrArg Prod.snd (both.injective (a₁ := (b',a)) (a₂ := (b,a')) eq))

/-- A set whose projections to two coordinates are both nonconstant contains a pair differing
in both coordinates, including when the two projections coincide. -/
private theorem common_pair {I P Q : Type*} (f : I → P) (g : I → Q)
    (hf : ¬ ∀ i j, f i = f j) (hg : ¬ ∀ i j, g i = g j) :
    ∃ i j, f i ≠ f j ∧ g i ≠ g j := by
  classical
  by_contra! h
  push Not at hf
  obtain ⟨i,j,hij⟩ := hf
  have ge := h i j hij
  apply hg
  have same (z : I) : g z = g i := by
    by_cases e : f z = f i
    · exact (h z j (e ▸ hij)).trans ge.symm
    · exact h z i e
  exact fun z w => (same z).trans (same w).symm

/-- The prime factors of `m` belong to the specified nonempty pair, with repetitions allowed. -/
structure TwoPrimes (m : ℕ) where
  p : ℕ
  q : ℕ
  primeP : p.Prime
  primeQ : q.Prime
  dividesP : p ∣ m
  dividesQ : q ∣ m
  exhaustive : ∀ r, r.Prime → r ∣ m → r = p ∨ r = q

/-- Every element of `S` has the same image modulo `p`. -/
def OneResidue {n : ℕ} (S : Finset (ZMod n)) (p : ℕ) (divides : p ∣ n) : Prop :=
  ∀ i j : S, ZMod.castHom divides (ZMod p) i.val = ZMod.castHom divides (ZMod p) j.val

private theorem avoids {n p : ℕ} [NeZero n] (d : p ∣ n) {x y : ZMod n}
    (h : ZMod.castHom d (ZMod p) x ≠ ZMod.castHom d (ZMod p) y) : ¬ p ∣ (x-y).val := by
  intro hd
  apply h
  rw [← sub_eq_zero, ← map_sub, ← ZMod.natCast_zmod_val (x-y), map_natCast,
    ZMod.natCast_eq_zero_iff]
  exact hd

private theorem residue_or_difference {n m : ℕ} [NeZero n] (A : Finset (ZMod n)) (s : TwoPrimes m)
    (hm : m ∣ n) : (∃ r, r.Prime ∧ ∃ hd : r ∣ m, OneResidue A r (hd.trans hm)) ∨
      ∃ x y : A, x ≠ y ∧ (x.val-y.val).val.Coprime m := by
  classical
  by_cases hp : OneResidue A s.p (s.dividesP.trans hm)
  · exact Or.inl ⟨s.p,s.primeP,s.dividesP,hp⟩
  by_cases hq : OneResidue A s.q (s.dividesQ.trans hm)
  · exact Or.inl ⟨s.q,s.primeQ,s.dividesQ,hq⟩
  obtain ⟨i,j,hi,hj⟩ := common_pair _ _ hp hq
  refine Or.inr ⟨i,j,fun eq => hi (eq ▸ rfl), Nat.coprime_of_dvd fun r hr hd hdm => ?_⟩
  obtain rfl | rfl := s.exhaustive r hr hdm
  · exact avoids _ hi hd
  · exact avoids _ hj hd

/-- A prime-index coset contains a whole factor. This rank conclusion is proved using only the
coprime-dilation theorem and the actual sizes of the two factors. -/
theorem factor_in_prime_coset {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (a : TwoPrimes A.card) (b : TwoPrimes B.card) :
    (∃ p, p.Prime ∧ p ∣ B.card ∧ ∃ d : p ∣ n, OneResidue A p d) ∨
    (∃ p, p.Prime ∧ p ∣ A.card ∧ ∃ d : p ∣ n, OneResidue B p d) := by
  have da : A.card ∣ n := ⟨B.card,(card_mul h).symm⟩
  have db : B.card ∣ n := ⟨A.card,(card_mul h).symm.trans (Nat.mul_comm ..)⟩
  obtain ha | ⟨x,y,hxy,hc⟩ := residue_or_difference A b db
  · obtain ⟨p,hp,d,hr⟩ := ha
    exact Or.inl ⟨p,hp,d,d.trans db,hr⟩
  obtain hb | ⟨u,v,huv,hd⟩ := residue_or_difference B a da
  · obtain ⟨p,hp,d,hr⟩ := hb
    exact Or.inr ⟨p,hp,d,d.trans da,hr⟩
  exact False.elim (crossed_differences h x y u v hxy huv ⟨hc,hd⟩)

end Musiclib.Math.Rhythm.Vuza
