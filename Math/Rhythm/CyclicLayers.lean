import Math.Rhythm.CosetSwitch

/-! # Mixed-radix coordinates in finite cyclic groups -/

namespace Musiclib.Math.Rhythm.Vuza.Switching

variable {m k : ℕ} [NeZero m] [NeZero k]

private def pr (m k : ℕ) : ZMod (m*k) →+* ZMod k := ZMod.castHom (dvd_mul_left k m) _
private def repr (m : ℕ) (x : ZMod k) : ZMod (m*k) := x.val
private def rest (k : ℕ) (x : ZMod (m*k)) : ZMod m := (x.val/k : ℕ)

private def embed (m k : ℕ) [NeZero m] : ZMod m →+ ZMod (m*k) where
  toFun x := ((x.val*k : ℕ) : ZMod (m*k))
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add, ← Nat.cast_add, ← Nat.add_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ _).mul_right' k)

private theorem v_embed (x : ZMod m) : ((embed m k) x).val = x.val*k := by
  change ((↑(x.val*k) : ZMod (m*k))).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right x.val_lt (NeZero.pos k))]

private theorem inj_embed : Function.Injective (embed m k) := by
  intro x y h
  have eq := congrArg ZMod.val h
  simp only [v_embed] at eq
  exact ZMod.val_injective m (Nat.eq_of_mul_eq_mul_right (NeZero.pos k) eq)

private theorem pr_embed (x : ZMod m) : pr m k (embed m k x) = 0 := by
  change pr m k (↑(x.val*k) : ZMod (m*k)) = 0
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private theorem pr_val (x : ZMod (m*k)) : (pr m k x).val = x.val % k := by
  have e := map_natCast (pr m k) x.val
  rw [ZMod.natCast_zmod_val] at e
  rw [e, ZMod.val_natCast]

private theorem v_repr (x : ZMod k) : (repr m x).val = x.val := by
  change ((x.val : ZMod (m*k))).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le x.val_lt (Nat.le_mul_of_pos_left k (NeZero.pos m)))]

private theorem repr_rest (x : ZMod (m*k)) : repr m (pr m k x) + embed m k (rest k x) = x := by
  have lt : x.val / k < m := (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr x.val_lt
  change (↑(pr m k x).val : ZMod (m*k)) + ↑((↑(x.val / k) : ZMod m).val*k) = x
  rw [pr_val, ZMod.val_natCast, Nat.mod_eq_of_lt lt, ← Nat.cast_add, Nat.mul_comm (x.val/k), Nat.mod_add_div,
    ZMod.natCast_zmod_val]

/-- The quotient records a residue modulo `k`; `embed` identifies the subgroup of multiples of `k`. -/
def cyclicLayers (m k : ℕ) [NeZero m] [NeZero k] : Layers (ZMod (m*k)) (ZMod m) (ZMod k) where
  proj := (pr m k).toAddMonoidHom
  embed := embed m k
  rep := repr m
  rem := rest k
  proj_embed := pr_embed
  proj_rep q := by change pr m k (q.val : ZMod (m*k)) = q; simp
  rep_zero := by simp [repr]
  rem_rep q := by simp [rest,v_repr,Nat.div_eq_of_lt q.val_lt]
  decompose := repr_rest
  rem_add g x := by
    apply inj_embed (k := k)
    apply add_left_cancel (a := repr m (pr m k g))
    rw [map_add, ← add_assoc, repr_rest]
    have e := repr_rest (g + embed m k x)
    simpa [pr_embed] using e

/-- An initial proper segment of the circle is aperiodic. Its only element whose predecessor
lies outside the segment is its first element. -/
private theorem interval_aperiodic {n l : ℕ} [NeZero n] (hl : 0 < l) (hn : l < n) (t : ZMod n)
    (h : Stable {x : ZMod n | x.val < l} t) : t = 0 := by
  by_contra ht
  have h₁ : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  have hn₁ : (1 : ZMod n) ≠ 0 := ZMod.val_pos.mp (by omega)
  have zero_in : (0 : ZMod n).val < l := by simpa using hl
  have t_in : t.val < l := by simpa using (h 0).mpr zero_in
  have htpos := ZMod.val_pos.mpr ht
  have pre : (t-1).val < l := by rw [ZMod.val_sub (by omega),h₁]; omega
  have hpre := (h (-1)).mp (show (-1+t).val < l by simpa [sub_eq_add_neg,add_comm] using pre)
  change (-1 : ZMod n).val < l at hpre
  rw [ZMod.neg_val, if_neg hn₁, h₁] at hpre
  omega

/-- The `k` canonical representatives give the short aperiodic digit tile in `Z/(mk)`. -/
def cyclicAxis (m k : ℕ) (hm : 1 < m) (hk : 1 < k) : Axis (ZMod (m*k)) (ZMod k) := by
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  have lt : k < m*k := by simpa using Nat.mul_lt_mul_of_pos_right hm (NeZero.pos k)
  let D := cyclicLayers m k
  have extra : embed m k 1 ≠ 0 := by
    intro e
    have h := inj_embed (k := k) (e.trans (map_zero _).symm)
    have v := congrArg ZMod.val h
    simp [ZMod.val_one'' (by omega : m ≠ 1)] at v
  refine ⟨D.proj,D.rep,D.proj_rep,D.rep_zero,1,?_,embed m k 1,extra,pr_embed _,?_⟩
  · exact ZMod.val_pos.mp (by rw [ZMod.val_one'' (by omega : k ≠ 1)]; decide)
  · intro t h
    apply interval_aperiodic (NeZero.pos k) lt t
    have mem (x : ZMod (m*k)) : x = D.rep (D.proj x) ↔ x.val < k := by
      change x = repr m (pr m k x) ↔ _
      rw [← (ZMod.val_injective _).eq_iff, v_repr, pr_val]
      constructor
      · intro e; exact e ▸ Nat.mod_lt _ (NeZero.pos k)
      · intro hx; exact (Nat.mod_eq_of_lt hx).symm
    intro x
    exact (mem _).symm.trans ((h x).trans (mem _))

/-- Transport the subgroup coordinates through the Chinese remainder isomorphism. -/
def Layers.reindex {G H H' K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup H'] [AddCommGroup K]
    (D : Layers G H K) (e : H ≃+ H') : Layers G H' K where
  proj := D.proj
  embed := D.embed.comp e.symm.toAddMonoidHom
  rep := D.rep
  rem g := e (D.rem g)
  proj_embed _ := D.proj_embed _
  proj_rep := D.proj_rep
  rep_zero := D.rep_zero
  rem_rep q := by simp [D.rem_rep]
  rem_add g x := by simp [D.rem_add]
  decompose g := by simp [D.decompose]

end Musiclib.Math.Rhythm.Vuza.Switching
