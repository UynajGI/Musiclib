import Math.Rhythm.Rank

/-! # Prime-size factors of a cyclic tiling -/

namespace Musiclib.Math.Rhythm.Vuza
open Finset Switching

/-- Dilating a prime-size tile by its cardinality makes the surviving representation
counts equal to that prime. Its scaled differences therefore preserve the complement. -/
theorem prime_factor_difference {n p : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (hp : p.Prime) (ha : A.card = p) (i j : A) : p • (i.val-j.val) ∈ periods B := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  apply period_of_closed
  intro b hb
  let x := p • i.val + b
  let P := univ.filter fun t : A × B => p • t.1.val + t.2.val = x
  have inj : Set.InjOn Prod.fst (P : Set (A × B)) := by
    rintro ⟨u,v⟩ hv ⟨w,z⟩ hz (rfl : u = w)
    have hv' : p • u.val + v.val = x := (mem_filter.mp hv).2
    have hz' : p • u.val + z.val = x := (mem_filter.mp hz).2
    exact Prod.ext rfl (Subtype.ext (add_left_cancel (hv'.trans hz'.symm)))
  have imageCard := card_image_of_injOn inj
  have le : P.card ≤ p := by
    rw [← imageCard]; simpa [ha] using (P.image Prod.fst).card_le_univ
  have pos : 0 < P.card := card_pos.mpr ⟨(i,⟨b,hb⟩),by simp [P,x]⟩
  have hc := prime_dilation_count (fun u : A => u.val) (fun v : B => v.val) h x (p := p)
  have zero : (P.card : ZMod p) = 0 := by
    simpa [P, sum_boole, ha, hp.one_lt.ne', Nat.sub_ne_zero_of_lt hp.one_lt] using hc
  have dvd := (ZMod.natCast_eq_zero_iff ..).mp zero
  have card : P.card = p := le_antisymm le (Nat.le_of_dvd pos dvd)
  have full : P.image Prod.fst = univ := eq_univ_of_card _ (by simpa [ha,imageCard,card])
  have hj : j ∈ P.image Prod.fst := full ▸ mem_univ _
  obtain ⟨⟨u,v⟩,hv,eq⟩ := mem_image.mp hj
  change u = j at eq
  subst u
  have he : p • j.val + v.val = p • i.val + b := (mem_filter.mp hv).2
  have e : b + p • (i.val-j.val) = v.val := by rw [smul_sub]; linear_combination -he
  exact e ▸ v.property

/-- If scaling all differences by `p` kills them, the tile lies in one fibre modulo `m`. -/
private theorem one_fibre {p m : ℕ} [NeZero p] [NeZero m] {x y : ZMod (p*m)}
    (h : p • (x-y) = 0) : (cyclicLayers p m).proj x = (cyclicLayers p m).proj y := by
  let d := (x-y).val
  have he : ((p*d : ℕ) : ZMod (p*m)) = 0 := by simpa [d,nsmul_eq_mul] using h
  have hd : m ∣ d := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p) ((ZMod.natCast_eq_zero_iff ..).mp he)
  apply sub_eq_zero.mp
  rw [← map_sub]
  change ZMod.castHom (dvd_mul_left m p) (ZMod m) (x-y) = 0
  rw [← ZMod.natCast_zmod_val (x-y),map_natCast,ZMod.natCast_eq_zero_iff]
  exact hd

/-- With an aperiodic complement the prime-size tile fills a whole coset. Translation by `m`
then preserves it in the group of order `p*m`. -/
theorem prime_factor_period_mul {p m : ℕ} [NeZero m] (hp : p.Prime)
    {A B : Finset (ZMod (p*m))} (h : Tiling A B) (ha : A.card = p) (hb : Aperiodic B) :
    (m : ZMod (p*m)) ∈ periods A := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let D := cyclicLayers p m
  obtain ⟨a,ha'⟩ := card_pos.mp (ha ▸ hp.pos)
  have fibre (x : A) : D.proj x.val = D.proj a :=
    one_fibre (hb _ (prime_factor_difference h hp ha x ⟨a,ha'⟩))
  have inj : Set.InjOn D.rem (A : Set (ZMod (p*m))) := by
    intro x hx y hy e
    calc x = _ := (D.decompose x).symm
         _ = y := by rw [show D.proj x = D.proj y from (fibre ⟨x,hx⟩).trans (fibre ⟨y,hy⟩).symm,e,D.decompose]
  have full : A.image D.rem = univ := eq_univ_of_card _ (by simp [card_image_of_injOn inj,ha])
  have mem (x : ZMod (p*m)) (hx : D.proj x = D.proj a) : x ∈ A := by
    have hx' : D.rem x ∈ A.image D.rem := full ▸ mem_univ _
    obtain ⟨y,hy,e⟩ := mem_image.mp hx'
    have eq : y = x := by
      calc y = _ := (D.decompose y).symm
           _ = x := by rw [show D.proj y = D.proj x from (fibre ⟨y,hy⟩).trans hx.symm,e,D.decompose]
    exact eq ▸ hy
  apply period_of_closed
  intro x hx
  apply mem
  have hz : D.proj (m : ZMod (p*m)) = 0 := by change ZMod.castHom (dvd_mul_left m p) (ZMod m) _ = _; simp
  rw [map_add,hz,add_zero,fibre ⟨x,hx⟩]

theorem prime_factor_period {n p : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (hp : p.Prime) (ha : A.card = p) (hb : Aperiodic B) : ((n/p : ℕ) : ZMod n) ∈ periods A := by
  have d : p ∣ n := ⟨B.card,(card_mul h).symm.trans (by rw [ha])⟩
  obtain ⟨m,rfl⟩ := d
  haveI : NeZero m := ⟨fun e => NeZero.ne (p*m) (by simp [e])⟩
  simpa [Nat.mul_div_cancel_left _ hp.pos] using prime_factor_period_mul hp h ha hb

/-- The standard translation of order `p` is nonzero. -/
theorem standard_period_ne_zero {n p : ℕ} [NeZero n] (hp : p.Prime) (d : p ∣ n) :
    ((n/p : ℕ) : ZMod n) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) d) hp.pos)
    (Nat.div_lt_self (NeZero.pos n) hp.one_lt)

theorem not_vuza_prime_factor {n : ℕ} [NeZero n] {A B : Finset (ZMod n)} (hp : A.card.Prime) :
    ¬ IsVuza A B := by
  rintro ⟨_,_,h,ha,hb⟩
  exact standard_period_ne_zero hp ⟨B.card,(card_mul h).symm⟩ (ha _ (prime_factor_period h hp rfl hb))

end Musiclib.Math.Rhythm.Vuza
