import Math.SetTheory.Forte
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Musiclib.Math.SetTheory.Cardinality
open Musiclib.Core Finset
open scoped Pointwise

def ways : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | d :: ds, k => ways ds k + if d ≤ k then ways ds (k - d) else 0

variable {α : Type*} [DecidableEq α]

private theorem fresh {a : α} {s : Finset α} (ha : a ∉ s) {u : Finset α}
    (hu : u ∈ s.powerset) : a ∉ u := fun e ↦ ha (mem_powerset.mp hu e)

theorem subset_sum (w : α → ℕ) (xs : List α) (hx : xs.Nodup) (k : ℕ) :
    ways (xs.map w) k =
      ∑ u ∈ xs.toFinset.powerset, if (∑ x ∈ u, w x) = k then 1 else 0 := by
  induction xs generalizing k with
  | nil => cases k <;> simp [ways]
  | cons a xs ih =>
    obtain ⟨ha, hd⟩ := List.nodup_cons.mp hx
    have hn : a ∉ xs.toFinset := by simpa using ha
    have dis : Disjoint xs.toFinset.powerset (xs.toFinset.powerset.image (insert a)) := by
      apply disjoint_left.mpr
      intro u hu h
      obtain ⟨v, _, rfl⟩ := mem_image.mp h
      exact fresh hn hu (mem_insert_self _ _)
    have inj : Set.InjOn (insert a) (↑xs.toFinset.powerset : Set (Finset α)) := by
      intro u hu v hv e
      simpa only [erase_insert (fresh hn hu), erase_insert (fresh hn hv)] using
        congrArg (fun t : Finset α ↦ t.erase a) e
    rw [List.map_cons, ways, List.toFinset_cons, powerset_insert, sum_union dis,
      sum_image inj, ih hd k]
    congr 1
    split
    · rename_i h
      rw [ih hd]
      apply sum_congr rfl
      intro u hu
      rw [sum_insert (fresh hn hu), show (∑ x ∈ u, w x) = k - w a ↔
        w a + (∑ x ∈ u, w x) = k by omega]
    · rename_i h
      symm
      apply sum_eq_zero
      intro u hu
      rw [sum_insert (fresh hn hu), ite_eq_right (by omega)]

theorem ways_card (w : α → ℕ) (xs : List α) (hx : xs.Nodup) (k : ℕ) :
    ways (xs.map w) k = (xs.toFinset.powerset.filter fun u ↦ (∑ x ∈ u, w x) = k).card := by
  rw [subset_sum w xs hx, sum_boole, Nat.cast_id]

abbrev Slice (k : ℕ) := {S : PcSet // S.card = k}

instance (k : ℕ) : MulAction TI (Slice k) where
  smul g S := ⟨g • S.val, (Finset.card_smul_finset g S.val).trans S.property⟩
  one_smul S := Subtype.ext (one_smul TI S.val)
  mul_smul g h S := Subtype.ext (mul_smul g h S.val)

def weight (g : TI) (r : PitchClass12) := (univ.filter (fun x ↦ representative g x = r)).card

def expand (g : TI) (s : PcSet) : PcSet := univ.filter fun x ↦ representative g x ∈ s

theorem expand_card (g : TI) (s : PcSet) : (expand g s).card = ∑ x ∈ s, weight g x :=
  (sum_card_fiberwise_eq_card_filter univ s (representative g)).symm

theorem expand_fixed (g : TI) (s : PcSet) : g • expand g s = expand g s := by
  ext x
  rw [← Finset.inv_smul_mem_iff]
  have h : representative g (g⁻¹ • x) = representative g x := by
    simpa using (rep_step g (g⁻¹ • x)).symm
  simp [expand, h]

theorem expand_reps (g : TI) (s : PcSet) (hs : s ⊆ reps g) : expand g s ∩ reps g = s := by
  ext x
  by_cases hx : x ∈ reps g
  · have h : representative g x = x := rep_id g ⟨x, hx⟩
    simp [expand, hx, h]
  · simp [hx, show x ∉ s from fun e ↦ hx (hs e)]

theorem reps_expand (g : TI) (s : PcSet) (h : g • s = s) : expand g (s ∩ reps g) = s := by
  ext x
  simp only [expand, mem_filter, mem_univ, true_and, mem_inter, rep_mem, and_true]
  exact mem_rep_iff g ⟨s, h⟩ x

def selected (g : TI) (k : ℕ) := (reps g).powerset.filter fun u ↦ (∑ x ∈ u, weight g x) = k

def fixedEquiv (g : TI) (k : ℕ) : MulAction.fixedBy (Slice k) g ≃ ↥(selected g k) where
  toFun S := ⟨S.val.val ∩ reps g, by
    have h : g • S.val.val = S.val.val :=
      congrArg (fun x : Slice k ↦ x.val) (show g • S.val = S.val from S.property)
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      by rw [← expand_card, reps_expand g _ h, S.val.property]⟩⟩
  invFun u := ⟨⟨expand g u.val, (expand_card g u.val).trans (mem_filter.mp u.property).2⟩,
    Subtype.ext (expand_fixed g u.val)⟩
  left_inv S := by
    have h : g • S.val.val = S.val.val :=
      congrArg (fun x : Slice k ↦ x.val) (show g • S.val = S.val from S.property)
    exact Subtype.ext (Subtype.ext (reps_expand g _ h))
  right_inv u := Subtype.ext (expand_reps g _ (mem_powerset.mp (mem_filter.mp u.property).1))

def orderedReps (g : TI) : List PitchClass12 :=
  ((List.range 12).map (fun k ↦ (k : PitchClass12))).filter fun x ↦ representative g x == x

theorem orderedReps_exact : ∀ g : TI,
    (orderedReps g).Nodup ∧ (orderedReps g).toFinset = reps g := by decide +kernel

def cycleLengths (g : TI) := (orderedReps g).map (weight g)

theorem fixed_count (g : TI) (k : ℕ) :
    Nat.card (MulAction.fixedBy (Slice k) g) = ways (cycleLengths g) k := by
  obtain ⟨hd, hr⟩ := orderedReps_exact g
  rw [Nat.card_congr (fixedEquiv g k), Nat.card_eq_fintype_card, Fintype.card_coe,
    cycleLengths, ways_card _ _ hd, hr]
  rfl

abbrev Classes (k : ℕ) := MulAction.orbitRel.Quotient TI (Slice k)

theorem burnside (k : ℕ) :
    (∑ g : TI, ways (cycleLengths g) k) = Nat.card (Classes k) * 24 := by
  classical
  let _ := Fintype.ofFinite (Classes k)
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group TI (Slice k)
  have fixed (g : TI) : Fintype.card (MulAction.fixedBy (Slice k) g) =
      ways (cycleLengths g) k := by
    simpa only [Nat.card_eq_fintype_card] using fixed_count g k
  simp_rw [fixed] at h
  rw [card_TI] at h
  rw [Nat.card_eq_fintype_card]
  exact h

def counts : Fin 13 → ℕ := ![1, 1, 6, 12, 29, 38, 50, 38, 29, 12, 6, 1, 1]

theorem all_sizes (k : Fin 13) : Nat.card (Classes k.val) = counts k := by
  have nums : ∀ j : Fin 13, (∑ g : TI, ways (cycleLengths g) j.val) = counts j * 24 := by
    decide +kernel
  have e := nums k
  rw [burnside] at e
  omega

end Musiclib.Math.SetTheory.Cardinality
