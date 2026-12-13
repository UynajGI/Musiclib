import Math.Transformational.Serialism

namespace Musiclib.Transformational.Serialism

variable {n : ℕ} [NeZero n]

def alternating (i : Fin n) : ZMod n :=
  if i.val % 2 = 0 then -((i.val / 2 : ℕ) : ZMod n) else ((i.val / 2 + 1 : ℕ) : ZMod n)

theorem alternating_val (i : Fin n) :
    (alternating i).val = if i.val = 0 then 0 else
      if i.val % 2 = 0 then n - i.val / 2 else i.val / 2 + 1 := by
  unfold alternating
  split_ifs with h h0 h0
  · simp [h0]
  · have lt : i.val / 2 < n := by omega
    have ne : ((i.val / 2 : ℕ) : ZMod n) ≠ 0 := by
      intro eq
      have e := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at e
      omega
    have : NeZero ((i.val / 2 : ℕ) : ZMod n) := ⟨ne⟩
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast_of_lt lt]
  · omega
  · exact ZMod.val_natCast_of_lt (by omega)

theorem alternating_bijective : Function.Bijective (alternating (n := n)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [ZMod.card]⟩
  intro i j h
  have e := congrArg ZMod.val h
  rw [alternating_val, alternating_val] at e
  exact Fin.ext (by split_ifs at e <;> omega)

def alternatingDelta (n i : ℕ) := if i % 2 = 0 then i + 1 else n - (i + 1)

omit [NeZero n] in
theorem adjacent_delta (i : ℕ) (hi : i + 1 < n) :
    alternating (n := n) ⟨i + 1, hi⟩ - alternating (n := n) ⟨i, by omega⟩ =
    (alternatingDelta n i : ZMod n) := by
  simp only [alternating, alternatingDelta]
  split_ifs with h h' h' <;> try omega
  · rw [Nat.cast_sub hi.le, ZMod.natCast_self]
    have e : (i + 1) / 2 + (i / 2 + 1) = i + 1 := by omega
    rw [sub_eq_add_neg, ← neg_add, ← Nat.cast_add, e, zero_sub]
  · rw [sub_neg_eq_add, ← Nat.cast_add, show (i + 1) / 2 + 1 + i / 2 = i + 1 by omega]

theorem even_all_intervals (even : n % 2 = 0) (d : ZMod n) (hd : d ≠ 0) :
    ∃! i : Fin (n - 1), alternating (n := n) ⟨i.val + 1, by omega⟩ -
      alternating (n := n) ⟨i.val, by omega⟩ = d := by
  have pos : d.val ≠ 0 := fun h ↦ hd (ZMod.val_injective n (by rw [h, ZMod.val_zero]))
  have lt := d.val_lt
  let j := if d.val % 2 = 1 then d.val - 1 else n - d.val - 1
  have hj : j < n - 1 := by unfold j; split <;> omega
  have e : alternatingDelta n j = d.val := by
    unfold alternatingDelta j
    split_ifs <;> omega
  refine ⟨⟨j, hj⟩, ?_, ?_⟩
  · exact (adjacent_delta (n := n) j (by omega)).trans (by rw [e, ZMod.natCast_zmod_val])
  · intro i hi
    have eq : (alternatingDelta n i.val : ZMod n) = d :=
      (adjacent_delta (n := n) i.val (by omega)).symm.trans hi
    have bound : alternatingDelta n i.val < n := by unfold alternatingDelta; split <;> omega
    have he := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt bound] at he
    apply Fin.ext
    change i.val = j
    unfold alternatingDelta at he e
    split_ifs at he e <;> omega

theorem alternating_twelve : ∀ i : Fin 12, alternating i = exampleRow i := by decide +kernel

end Musiclib.Transformational.Serialism
