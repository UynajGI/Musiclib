import Math.SetTheory.Orbits
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

namespace Musiclib.Math.SetTheory.PrimeForm
open Musiclib.Core Musiclib.Math.Tuning.Scale
open scoped Pointwise

def ascending (A : PcSet) := (A.image ZMod.val).sort (· ≤ ·)

theorem mem_ascending (A : PcSet) (x : PitchClass12) : x.val ∈ ascending A ↔ x ∈ A := by
  rw [ascending, Finset.mem_sort]
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    exact ZMod.val_injective 12 e ▸ hy
  · exact fun h ↦ Finset.mem_image.mpr ⟨x, h, rfl⟩

def key (rightFirst : Bool) (A : PcSet) : List ℕ :=
  (if 0 ∈ A then 0 else 1) :: A.sup ZMod.val ::
    (if rightFirst then (ascending A).reverse else ascending A)

theorem injective (r : Bool) : Function.Injective (key r) := by
  intro A B e
  have h : ascending A = ascending B := by
    have t := (List.cons.inj (List.cons.inj e).2).2
    cases r
    · exact t
    · change (ascending A).reverse = (ascending B).reverse at t
      simpa using congrArg List.reverse t
  ext x
  rw [← mem_ascending, ← mem_ascending B, h]

theorem mem_orbit (A B : PcSet) : B ∈ tiOrbit A ↔ inversionRel.r A B := by
  simp [tiOrbit, inversionRel]

abbrev IsForm (r : Bool) (A B : PcSet) :=
  B ∈ tiOrbit A ∧ ∀ g : TI, key r B ≤ key r (g • A)

theorem least {r : Bool} {A B : PcSet} (h : IsForm r A B) {C : PcSet}
    (hc : inversionRel.r A C) : key r B ≤ key r C := by
  obtain ⟨g, rfl⟩ := hc
  exact h.2 g

theorem same_orbit {r s : Bool} {A B C : PcSet} (h : IsForm r A B) (k : IsForm s A C) :
    inversionRel.r B C :=
  inversionRel.trans (inversionRel.symm ((mem_orbit _ _).mp h.1)) ((mem_orbit _ _).mp k.1)

theorem equal_iff {r : Bool} {A B C D : PcSet} (h : IsForm r A B) (k : IsForm r C D) :
    B = D ↔ inversionRel.r A C := by
  have ab := (mem_orbit _ _).mp h.1
  have cd := (mem_orbit _ _).mp k.1
  constructor
  · rintro rfl
    exact inversionRel.trans ab (inversionRel.symm cd)
  · intro ac
    exact injective r (le_antisymm (least h (inversionRel.trans ac cd))
      (least k (inversionRel.trans (inversionRel.symm ac) ab)))

theorem unique (r : Bool) (A : PcSet) : ∃! B, IsForm r A B := by
  have ne : (tiOrbit A).Nonempty := ⟨A, (mem_orbit A A).mpr (inversionRel.refl A)⟩
  obtain ⟨B, hb, hm⟩ := Finset.exists_min_image (tiOrbit A) (key r) ne
  have h : IsForm r A B := ⟨hb, fun g ↦ hm _ ((mem_orbit _ _).mpr ⟨g, rfl⟩)⟩
  exact ⟨B, h, fun _ k ↦ (equal_iff k h).mpr (inversionRel.refl A)⟩

theorem complement_iff (A B : PcSet) : inversionRel.r Aᶜ Bᶜ ↔ inversionRel.r A B := by
  have comm (g : TI) (S : PcSet) : g • Sᶜ = (g • S)ᶜ := by
    ext x
    rw [← Finset.inv_smul_mem_iff, Finset.mem_compl, Finset.mem_compl,
      ← Finset.inv_smul_mem_iff]
  constructor
  · rintro ⟨g, e⟩
    rw [comm] at e
    exact ⟨g, by simpa using congrArg (fun s : PcSet ↦ sᶜ) e⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, comm _ _⟩

theorem five_twenty :
    IsForm false {0, 1, 3, 7, 8} {0, 1, 3, 7, 8} ∧
    IsForm true {0, 1, 3, 7, 8} {0, 1, 5, 6, 8} ∧
    ({0, 1, 3, 7, 8} : PcSet) ≠ {0, 1, 5, 6, 8} ∧
    ({0, 1, 2, 4, 7, 8, 9} : PcSet) ∈ tiOrbit ({0, 1, 3, 7, 8} : PcSet)ᶜ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem six_partners :
    let A : PcSet := {0, 1, 2, 3, 5, 6}
    let B : PcSet := {0, 1, 2, 3, 4, 7}
    B ∈ tiOrbit Aᶜ ∧ B ∉ tiOrbit A ∧ (∀ k, directedCount A k = directedCount B k) ∧
      (∀ i, intervalVector A i = intervalVector B i) := by
  decide +kernel

end Musiclib.Math.SetTheory.PrimeForm
