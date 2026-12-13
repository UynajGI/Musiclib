import Math.SetTheory.Cardinality
import Math.SetTheory.Orders
import Mathlib.Order.Interval.Finset.Nat

namespace Musiclib.Math.SetTheory.Cardinality
open scoped Pointwise

variable {k : ℕ}

noncomputable def entry (o : PcSet ≃ Fin 4096) (A : Slice k) :
    ↥(classification inversionRel o k) :=
  ⟨canonical inversionRel o A.val, Finset.mem_image.mpr ⟨A.val, by simp [A.property], rfl⟩⟩

theorem entry_iff (o : PcSet ≃ Fin 4096) (A B : Slice k) :
    entry o A = entry o B ↔ (MulAction.orbitRel TI (Slice k)).r A B := by
  rw [Subtype.ext_iff]
  change canonical inversionRel o A.val = canonical inversionRel o B.val ↔ ∃ g : TI, g • B = A
  rw [canonical_iff]
  constructor
  · intro h
    obtain ⟨g, e⟩ := inversionRel.symm h
    exact ⟨g, Subtype.ext e⟩
  · rintro ⟨g, e⟩
    exact inversionRel.symm ⟨g, congrArg (fun s : Slice k ↦ s.val) e⟩

noncomputable def catalog (o : PcSet ≃ Fin 4096) (k : ℕ) :
    Classes k ≃ ↥(classification inversionRel o k) := by
  refine Equiv.ofBijective (Quotient.lift (entry o) (fun A B ↦ (entry_iff o A B).mpr)) ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ A =>
      induction b using Quotient.inductionOn with
      | _ B => exact fun e ↦ Quotient.sound ((entry_iff o A B).mp e)
  · rintro ⟨B, h⟩
    obtain ⟨A, ha, e⟩ := Finset.mem_image.mp h
    exact ⟨Quotient.mk _ (⟨A, (Finset.mem_powersetCard.mp ha).2⟩ : Slice k), Subtype.ext e⟩

theorem classification_card (o : PcSet ≃ Fin 4096) (k : Fin 13) :
    (classification inversionRel o k.val).card = counts k := by
  rw [← all_sizes, Nat.card_congr (catalog o k.val), Nat.card_eq_fintype_card, Fintype.card_coe]

end Musiclib.Math.SetTheory.Cardinality

namespace Musiclib.Math.SetTheory.Numbering
open Finset

def vector (A : PcSet) := (List.finRange 6).map (intervalVector A)

def priority (late : PcSet → Bool) (A : PcSet) : List ℕ :=
  (if late A then 0 else 1) :: vector A

def serial (S : Finset PcSet) (late : PcSet → Bool) (A : PcSet) :=
  (S.filter fun B ↦ priority late A < priority late B).card + 1

theorem earlier {S : Finset PcSet} {late : PcSet → Bool} {A B : PcSet}
    (ha : A ∈ S) (h : priority late B < priority late A) : serial S late A < serial S late B := by
  apply Nat.add_lt_add_right
  apply card_lt_card
  constructor
  · intro C hc
    obtain ⟨m, e⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨m, h.trans e⟩
  · intro sub
    exact (lt_irrefl _) (mem_filter.mp (sub (mem_filter.mpr ⟨ha, h⟩))).2

theorem serial_iff (S : Finset PcSet) (late : PcSet → Bool) {A B : PcSet}
    (ha : A ∈ S) (hb : B ∈ S) :
    serial S late A = serial S late B ↔ late A = late B ∧ vector A = vector B := by
  have pair : priority late A = priority late B ↔ late A = late B ∧ vector A = vector B := by
    cases a : late A <;> cases b : late B <;> simp [priority, a, b]
  rw [← pair]
  constructor
  · intro h
    rcases lt_trichotomy (priority late A) (priority late B) with e | e | e
    · exact False.elim ((earlier hb e).ne h.symm)
    · exact e
    · exact False.elim ((earlier ha e).ne h)
  · intro e
    simp only [serial, e]

def Separates (S : Finset PcSet) (late : PcSet → Bool) :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → vector A = vector B → late A ≠ late B

theorem serial_inj_iff (S : Finset PcSet) (late : PcSet → Bool) :
    Set.InjOn (serial S late) S ↔ Separates S late := by
  constructor
  · intro h A ha B hb ne e p
    exact ne (h ha hb ((serial_iff S late ha hb).mpr ⟨p, e⟩))
  intro h A ha B hb e
  obtain ⟨same, tied⟩ := (serial_iff S late ha hb).mp e
  by_contra ne
  exact h A ha B hb ne tied same

theorem consecutive {S : Finset PcSet} {late : PcSet → Bool} (h : Separates S late) :
    S.image (serial S late) = Icc 1 S.card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hi
    rw [mem_Icc, serial]
    refine ⟨Nat.succ_pos _, Nat.succ_le_of_lt (card_lt_card ?_)⟩
    exact ⟨filter_subset _ _, fun sub ↦ (lt_irrefl _) (mem_filter.mp (sub ha)).2⟩
  · rw [card_image_of_injOn ((serial_inj_iff _ _).mpr h), Nat.card_Icc]
    omega

theorem four_note_order :
    let A : PcSet := {0, 2, 3, 5}
    let B : PcSet := {0, 1, 3, 5}
    PrimeForm.ascending B < PrimeForm.ascending A ∧ vector B < vector A := by decide +kernel

theorem z_pair :
    let A : PcSet := {0, 1, 4, 6}
    let B : PcSet := {0, 1, 3, 7}
    vector A = vector B ∧ A ≠ B ∧ priority (· == B) B < priority (· == B) A := by
  decide +kernel

end Musiclib.Math.SetTheory.Numbering
