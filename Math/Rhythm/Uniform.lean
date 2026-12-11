import Math.Rhythm.StandardPeriods

/-! # A common excluded difference for complements at order `p^a q` -/

namespace Musiclib.Math.Rhythm.Vuza
open Switching Finset

/-- Two entries of the set differ by the given directed step. -/
def HasStep {n : ℕ} (S : Finset (ZMod n)) (t : ZMod n) := ∃ x ∈ S, x+t ∈ S

theorem no_step_of_tiling_period {n : ℕ} {A B : Finset (ZMod n)} (h : Tiling A B)
    (ha : A.Nonempty) {t : ZMod n} (ht : t ≠ 0) (per : t ∈ periods A) : ¬ HasStep B t := by
  obtain ⟨a,ha⟩ := ha
  rintro ⟨b,hb,hbt⟩
  let u : A × B := (⟨a+t,(per a).mpr ha⟩,⟨b,hb⟩)
  let v : A × B := (⟨a,ha⟩,⟨b+t,hbt⟩)
  have e : u.1.val + u.2.val = v.1.val + v.2.val := by change a+t+b=a+(b+t); abel
  have he : a+t=a := congrArg (fun w : A × B => w.1.val) (h.injective e)
  exact ht (add_left_cancel (he.trans (add_zero a).symm))

private theorem dilated_tiling {n q : ℕ} [NeZero n] {A B : Finset (ZMod n)} (h : Tiling A B)
    (hq : 0 < q) (cop : q.Coprime A.card) : Tiling (A.image (q • ·)) B := by
  have H := coprime_dilation (fun a : A => a.val) (fun b : B => b.val) h q hq (by simpa using cop)
  constructor
  · rintro ⟨⟨u,hu⟩,b⟩ ⟨⟨v,hv⟩,d⟩ e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    have eq := H.injective (a₁ := (⟨a,ha⟩,b)) (a₂ := (⟨c,hc⟩,d)) e
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun w : A × B => q • w.1.val) eq)
    · exact congrArg (fun w : A × B => w.2) eq
  · intro x
    obtain ⟨⟨a,b⟩,e⟩ := H.surjective x
    exact ⟨(⟨q • a.val,mem_image.mpr ⟨a.val,a.property,rfl⟩⟩,b),e⟩

/-- Over a prime-power subgroup the canonical translation preserves either the single tile
or the whole complement, since it is the same translation in every fibre. -/
theorem primePower_slices (p q a : ℕ) (hp : p.Prime) [NeZero p] [NeZero q]
    {A B : Finset (ZMod (p^(a+1)*q))} (h : Tiling A B) {c : ZMod q}
    (hc : ∀ x ∈ A, (cyclicLayers (p^(a+1)) q).proj x = c) (hb : Aperiodic B) :
    (((p^(a+1)*q)/p : ℕ) : ZMod (p^(a+1)*q)) ∈ periods A := by
  let D := cyclicLayers (p^(a+1)) q
  let t : ZMod (p^(a+1)) := p^a
  have dp : p ∣ p^(a+1) := dvd_pow_self _ (by omega)
  have et : D.embed t = (((p^(a+1)*q)/p : ℕ) : ZMod (p^(a+1)*q)) := by
    simpa [t,pow_succ,Nat.mul_div_cancel _ hp.pos] using embed_standard (m := p^(a+1)) (k := q) hp dp
  rw [← et]
  apply Fibre.period_of_single hc
  by_contra ht
  have hs (i : ZMod q) := (periodic_primePower p a hp _ _ (Fibre.tiling h hc i)).resolve_left ht
  have e := congrArg D.rem (hb _ (Fibre.period_of_slices hs))
  apply standard_period_ne_zero hp dp
  simpa only [D,Layers.rem_embed,Layers.rem_zero,pow_succ,Nat.mul_div_cancel _ hp.pos,Nat.cast_pow] using e

/-- When `q` is coprime to the first tile's size, its dilate by `q` lies in the pure
`p`-group. An aperiodic complement cannot even contain a pair at the standard `p` step. -/
theorem no_step_of_coprime_size (p q a : ℕ) (hp : p.Prime) (hq : q.Prime)
    {A B : Finset (ZMod (p^(a+1)*q))} (h : Tiling A B) (cop : q.Coprime A.card) (hb : Aperiodic B) :
    ¬ HasStep B ((((p^(a+1)*q)/p : ℕ)) : ZMod (p^(a+1)*q)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let C := A.image (q • ·)
  have til : Tiling C B := dilated_tiling h hq.pos cop
  have zero (x) (hx : x ∈ C) : (cyclicLayers (p^(a+1)) q).proj x = 0 := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have pos : 0 < C.card*B.card := by rw [card_mul til]; exact NeZero.pos _
  have ne : C.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right pos)
  have dp : p ∣ p^(a+1) := dvd_pow_self _ (by omega)
  exact no_step_of_tiling_period til ne (standard_period_ne_zero hp (dp.trans (dvd_mul_right ..)))
    (primePower_slices p q a hp til zero hb)

end Musiclib.Math.Rhythm.Vuza
