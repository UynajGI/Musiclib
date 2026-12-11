import Math.SetTheory.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Burnside counting of the Forte classes, including both the empty and full sets -/

namespace Musiclib.Math.SetTheory

open Musiclib.Core
open scoped Pointwise

/-- One representative of each cycle: the residue modulo gcd for rotations, or the
smaller pitch of a reflected pair. -/
private def representative (g : TI) (x : PitchClass12) : PitchClass12 :=
  match g with
  | .r k => (x.val % (Nat.gcd 12 k.val) : ℕ)
  | .sr k => (min x.val ((DihedralGroup.sr k • x : PitchClass12).val) : ℕ)

private def reps (g : TI) : PcSet := Finset.univ.image (representative g)

private theorem rep_mem (g : TI) (x : PitchClass12) : representative g x ∈ reps g :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

private theorem rep_step : ∀ (g : TI) (x : PitchClass12),
    representative g (g • x) = representative g x := by decide +kernel

private theorem rep_in_cycle : ∀ (g : TI) (x : PitchClass12),
    ∃ n : Fin 12, (g ^ n.val) • x = representative g x := by decide +kernel

private theorem rep_id (g : TI) (x : reps g) : representative g x = x := by
  have h : ∀ (g : TI) (z : PitchClass12),
      representative g (representative g z) = representative g z := by decide +kernel
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp x.property
  rw [← hz, h]

private theorem mem_rep_iff (g : TI) (s : MulAction.fixedBy PcSet g) (x : PitchClass12) :
    representative g x ∈ s.val ↔ x ∈ s.val := by
  obtain ⟨n, hn⟩ := rep_in_cycle g x
  have hp (m : ℕ) : g ^ m • s.val = s.val := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, show g • s.val = s.val from s.property, ih]
  simpa only [hn, hp] using
    (Finset.smul_mem_smul_finset_iff (g ^ n.val) (b := x) (s := s.val))

/-- A fixed pitch-class set consists of the entire cycles for a chosen subset of representatives. -/
private noncomputable def fixedEquiv (g : TI) : MulAction.fixedBy PcSet g ≃ Set (reps g) := by
  classical
  refine {
    toFun := fun s r => r.val ∈ s.val
    invFun := fun t => ⟨Finset.univ.filter (fun x => (⟨representative g x, rep_mem g x⟩ : reps g) ∈ t), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · change g • _ = _
    ext x
    rw [← Finset.inv_smul_mem_iff]
    have h : representative g (g⁻¹ • x) = representative g x := by
      simpa using (rep_step g (g⁻¹ • x)).symm
    simp [h]
  · intro s
    apply Subtype.ext
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_rep_iff g s x
  · intro t
    ext r
    change r.val ∈ Finset.univ.filter _ ↔ r ∈ t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have he : (⟨representative g r, rep_mem g r⟩ : reps g) = r := Subtype.ext (rep_id g r)
    rw [he]

private theorem card_fixedBy (g : TI) : Nat.card (MulAction.fixedBy PcSet g) = 2 ^ (reps g).card := by
  classical
  rw [Nat.card_congr (fixedEquiv g), Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_coe]

/-- Contributions of the twelve rotations and the twelve reflections to the Burnside sum. -/
theorem fixedSetSubtotals :
    (∑ k : ZMod 12, Nat.card (MulAction.fixedBy PcSet (DihedralGroup.r k))) = 4224 ∧
    (∑ k : ZMod 12, Nat.card (MulAction.fixedBy PcSet (DihedralGroup.sr k))) = 1152 := by
  simp_rw [card_fixedBy]
  decide +kernel

private theorem burnsideNumerator : (∑ g : TI, 2 ^ (reps g).card : ℕ) = 5376 := by decide +kernel

/-- Burnside's lemma applied to all 4096 subsets of the twelve pitch classes. -/
theorem ForteClassCount : Nat.card ForteClass = 224 := by
  classical
  let _ := Fintype.ofFinite ForteClass
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group TI PcSet
  have fixed (g : TI) : Fintype.card (MulAction.fixedBy PcSet g) = 2 ^ (reps g).card := by
    simpa only [Nat.card_eq_fintype_card] using card_fixedBy g
  simp_rw [fixed] at h
  rw [burnsideNumerator, card_TI] at h
  rw [Nat.card_eq_fintype_card]
  change 5376 = Fintype.card ForteClass * 24 at h
  omega

end Musiclib.Math.SetTheory
