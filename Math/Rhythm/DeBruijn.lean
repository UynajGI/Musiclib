import Math.Rhythm.CyclicLayers

/-! # Aperiodic cyclic tilings on every order outside the six good shapes -/

namespace Musiclib.Math.Rhythm.Vuza
open Switching Finset

private theorem tiling_of_covers {n : ℕ} [NeZero n] (S R : Set (ZMod n)) (h : Covers S R) :
    Tiling S.toFinite.toFinset R.toFinite.toFinset := by
  classical
  apply (tiling_iff_unique _ _).2
  intro g
  obtain ⟨a,⟨ha,hr⟩,hu⟩ := h g
  refine ⟨(⟨a,by simpa using ha⟩,⟨g-a,by simpa using hr⟩),by simp,?_⟩
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ he
  change x+y = g at he
  have ey : y = g-x := by rw [← he]; simp
  have ex := hu x ⟨by simpa using hx, by simpa [← ey] using hy⟩
  apply Prod.ext <;> apply Subtype.ext
  · exact ex
  · exact ey.trans (congrArg (g-·) ex)

private theorem large_factors {n : ℕ} [NeZero n] (hn : 1 < n) {A B : Finset (ZMod n)}
    (card : A.card*B.card = n) (hb : Aperiodic B) : 1 < A.card := by
  by_contra! h
  have ha : A.card = 1 := by
    have pos : 0 < A.card*B.card := by omega
    have := Nat.pos_of_mul_pos_right pos
    omega
  rw [ha, one_mul] at card
  have hu : B = univ := eq_univ_of_card B (by simpa using card)
  have ht : (1 : ZMod n) ∈ periods B := by rw [hu]; intro x; simp
  have eq := congrArg ZMod.val (hb 1 ht)
  simp [ZMod.val_one'' (by omega : n ≠ 1)] at eq

/-- Two coprime composite blocks and an extra nontrivial factor suffice. The two dimensions
inside each block may themselves be composite. Neither factor's aperiodicity is assumed. -/
theorem deBruijn_blocks (a b c d k : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d)
    (hk : 1 < k) (cop : (a*b).Coprime (c*d)) : ∃ A B : Finset (ZMod (a*b*(c*d)*k)), IsVuza A B := by
  classical
  letI : NeZero a := ⟨by omega⟩
  letI : NeZero b := ⟨by omega⟩
  letI : NeZero c := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  letI : Fact (1 < k) := ⟨hk⟩
  let X := cyclicAxis a b ha hb
  let Y := cyclicAxis c d hc hd
  let D := (cyclicLayers (a*b*(c*d)) k).reindex (ZMod.chineseRemainder cop).toAddEquiv
  let S := D.lifted (rect X Y)
  let R := D.switched (row X Y) (col X Y)
  let A := S.toFinite.toFinset
  let B := R.toFinite.toFinset
  have til : Tiling A B := tiling_of_covers S R (D.switched_covers (row_covers X Y) (col_covers X Y))
  have aperA : Aperiodic A := by
    intro t ht
    exact D.lifted_aperiodic (rect_zero X Y) (rect_aperiodic X Y) t (fun x => by simpa [A,S] using ht x)
  have aperB : Aperiodic B := by
    intro t ht
    exact D.switched_aperiodic (row_not_translate_col X Y) (joint_aperiodic X Y) t
      (fun x => by simpa [B,R] using ht x)
  have hn : 1 < a*b*(c*d)*k := hk.trans_le (Nat.le_mul_of_pos_left k (by positivity))
  have card := card_mul til
  exact ⟨A,B,large_factors hn card aperB,large_factors hn (by rwa [Nat.mul_comm]) aperA,til,aperA,aperB⟩

/-- Unconditional existence on every non-good order greater than one, with nontrivial factors. -/
theorem exists_vuza_of_not_goodShape {n : ℕ} (hn : 1 < n) (h : ¬ GoodShape n) :
    ∃ A B : Finset (ZMod n), IsVuza A B := by
  obtain ⟨a,b,c,d,k,ha,hb,hc,hd,cop,hk,rfl⟩ := (goodShape_or_blocks n hn).resolve_left h
  exact deBruijn_blocks a b c d k ha.one_lt hb.one_lt hc.one_lt hd.one_lt hk cop

end Musiclib.Math.Rhythm.Vuza
