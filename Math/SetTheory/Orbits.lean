import Math.SetTheory.Fourier
import Math.SetTheory.Forte
import Math.Tuning.TwelveTone
import Mathlib.Data.Finset.Powerset

namespace Musiclib.Math.SetTheory
open Musiclib.Core Musiclib.Math.Tuning.Scale
open scoped Pointwise

variable {n : ℕ}

def affineImage (u : (ZMod n)ˣ) (a : ZMod n) (S : Finset (ZMod n)) :=
  S.image fun x ↦ (u : ZMod n) * x + a

theorem affine_comp (u v : (ZMod n)ˣ) (a b : ZMod n) (S : Finset (ZMod n)) :
    affineImage v b (affineImage u a S) = affineImage (v * u) ((v : ZMod n) * a + b) S := by
  simp [affineImage, Finset.image_image, Function.comp_def, mul_add, mul_assoc, add_assoc]

theorem affine_undo (u : (ZMod n)ˣ) (a : ZMod n) (S : Finset (ZMod n)) :
    affineImage u⁻¹ (-((↑(u⁻¹) : ZMod n) * a)) (affineImage u a S) = S := by
  rw [affine_comp]
  simp [affineImage]

theorem affine_card (u : (ZMod n)ˣ) (a : ZMod n) (S : Finset (ZMod n)) :
    (affineImage u a S).card = S.card := by
  apply le_antisymm Finset.card_image_le
  exact (congrArg Finset.card (affine_undo u a S).symm).le.trans Finset.card_image_le

def affineRel (n : ℕ) : Setoid (Finset (ZMod n)) where
  r A B := ∃ u a, affineImage u a A = B
  iseqv := by
    constructor
    · intro A
      exact ⟨1, 0, by simp [affineImage]⟩
    · rintro A _ ⟨u, a, rfl⟩
      exact ⟨_, _, affine_undo u a A⟩
    · rintro A _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩
      exact ⟨_, _, (affine_comp u v a b A).symm⟩

def transpositionRel : Setoid PcSet where
  r A B := ∃ t, T t • A = B
  iseqv := by
    constructor
    · intro A
      exact ⟨0, one_smul TI A⟩
    · rintro A _ ⟨t, rfl⟩
      exact ⟨-t, inv_smul_smul (T t) A⟩
    · rintro A _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
      exact ⟨s + t, mul_smul (T s) (T t) A⟩

def inversionRel : Setoid PcSet where
  r A B := ∃ g : TI, g • A = B
  iseqv := by
    constructor
    · intro A
      exact ⟨1, one_smul TI A⟩
    · rintro A _ ⟨g, rfl⟩
      exact ⟨g⁻¹, inv_smul_smul g A⟩
    · rintro A _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, mul_smul h g A⟩

def homometricRel : Setoid PcSet := Setoid.ker directedCount

theorem inversion_affine (A B : PcSet) (h : inversionRel.r A B) : (affineRel 12).r A B := by
  obtain ⟨g, rfl⟩ := h
  rw [← Finset.image_smul]
  cases g with
  | r k =>
    refine ⟨1, k, ?_⟩
    apply Finset.image_congr
    intro x _
    change _ = x + k
    simp
  | sr k =>
    refine ⟨-1, -k, ?_⟩
    apply Finset.image_congr
    intro x _
    change _ = -x - k
    simp [sub_eq_add_neg]

theorem inversion_homometric (A B : PcSet) (h : inversionRel.r A B) : homometricRel.r A B := by
  obtain ⟨g, rfl⟩ := h
  change directedCount A = directedCount (g • A)
  funext t
  rw [directedCount_smul]

noncomputable section
open scoped Classical

def numbers (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A : PcSet) :=
  (Finset.univ.filter (fun B ↦ R.r A B)).image order

theorem number_mem (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A B : PcSet) :
    order B ∈ numbers R order A ↔ R.r A B := by
  simp [numbers, order.injective.eq_iff]

def canonical (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A : PcSet) : PcSet :=
  order.symm ((numbers R order A).min' ⟨order A, (number_mem R order A A).mpr (R.refl A)⟩)

theorem canonical_related (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A : PcSet) :
    R.r A (canonical R order A) := by
  apply (number_mem R order A _).mp
  rw [canonical, Equiv.apply_symm_apply]
  exact Finset.min'_mem ..

theorem canonical_iff (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A B : PcSet) :
    canonical R order A = canonical R order B ↔ R.r A B := by
  constructor
  · intro eq
    have h := canonical_related R order A
    rw [eq] at h
    exact R.trans h (R.symm (canonical_related R order B))
  · intro h
    have same : numbers R order A = numbers R order B := by
      ext i
      obtain ⟨C, rfl⟩ := order.surjective i
      rw [number_mem, number_mem]
      exact ⟨R.trans (R.symm h), R.trans h⟩
    have eqMin {U V : Finset (Fin 4096)} (eq : U = V) (u : U.Nonempty) (v : V.Nonempty) :
        U.min' u = V.min' v := by subst V; rfl
    unfold canonical
    apply congrArg order.symm
    exact eqMin same _ _

def classification (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (k : ℕ) :=
  (Finset.univ.powersetCard k).image (canonical R order)

theorem classification_complete (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (A : PcSet) :
    ∃! B, B ∈ classification R order A.card ∧ R.r A B := by
  refine ⟨canonical R order A, ⟨Finset.mem_image.mpr ⟨A, by simp, rfl⟩,
    canonical_related R order A⟩, ?_⟩
  rintro B ⟨hb, h⟩
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hb
  exact (canonical_iff R order C A).mpr (R.trans (canonical_related R order C) (R.symm h))

theorem fixed_card_count (R : Setoid PcSet) (order : PcSet ≃ Fin 4096) (k : ℕ) :
    (classification R order k).card =
      (Finset.univ.filter fun A : PcSet ↦ ∃ B : PcSet, B.card = k ∧ R.r B A ∧
        canonical R order A = A).card := by
  congr 1
  ext A
  simp only [classification, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powersetCard, Finset.subset_univ]
  constructor
  · rintro ⟨B, h, rfl⟩
    have related := canonical_related R order B
    exact ⟨B, h, related, (canonical_iff R order _ _).mpr (R.symm related)⟩
  · rintro ⟨B, h, rel, fixed⟩
    exact ⟨B, h, ((canonical_iff R order _ _).mpr rel).trans fixed⟩

theorem classification_count (R : Setoid PcSet) (u v : PcSet ≃ Fin 4096) (k : ℕ) :
    (classification R u k).card = (classification R v k).card := by
  have le (a b : PcSet ≃ Fin 4096) :
      (classification R a k).card ≤ (classification R b k).card := by
    have eq : (classification R b k).image (canonical R a) = classification R a k := by
      rw [classification, classification, Finset.image_image]
      refine Finset.image_congr fun A _ ↦ ?_
      exact (canonical_iff R a _ _).mpr (R.symm (canonical_related R b A))
    rw [← eq]
    exact Finset.card_image_le
  exact le_antisymm (le u v) (le v u)

theorem orbit_examples :
    transpositions ∅ = {∅} ∧ tiOrbit Finset.univ = {Finset.univ} ∧
    (transpositions ({0, 4, 8} : PcSet)).card = 4 ∧
    ({0, 3, 7} : PcSet) ∈ tiOrbit {0, 4, 7} ∧
    ({0, 3, 7} : PcSet) ∉ transpositions {0, 4, 7} ∧
    ({0, 5} : PcSet) ∉ tiOrbit {0, 1} ∧
    directedCount {0, 1} 1 ≠ directedCount {0, 5} 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem affine_not_homometric : (affineRel 12).r {0, 1} {0, 5} ∧
    ¬ homometricRel.r {0, 1} {0, 5} := by
  refine ⟨⟨⟨5, 5, by decide, by decide⟩, 0, by decide +kernel⟩, ?_⟩
  intro e
  exact orbit_examples.2.2.2.2.2.2 (congrFun (show directedCount _ = directedCount _ from e) 1)

end
end Musiclib.Math.SetTheory
