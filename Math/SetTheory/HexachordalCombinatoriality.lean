import Math.SetTheory.Basic

/-! # Hexachordal combinatoriality for ordered twelve-tone rows -/

namespace Musiclib.Math.SetTheory

open Musiclib.Core
open scoped Pointwise

/-- Every pitch occurs exactly once in a twelve-tone row. -/
abbrev ToneRow := Fin 12 ≃ PitchClass12

namespace ToneRow

def firstPositions : Finset (Fin 12) := Finset.univ.filter fun i => i.val < 6

def firstHexachord (row : ToneRow) : PcSet := firstPositions.map row.toEmbedding

def secondHexachord (row : ToneRow) : PcSet := firstPositionsᶜ.map row.toEmbedding

theorem card_firstHexachord (row : ToneRow) : (firstHexachord row).card = 6 := by
  rw [firstHexachord, Finset.card_map]
  decide +kernel

theorem second_eq_compl (row : ToneRow) : secondHexachord row = (firstHexachord row)ᶜ := by
  ext p
  simp [secondHexachord, firstHexachord, Finset.mem_map_equiv]

/-- Apply a pitch-class transformation without reordering the row positions. -/
def transform (g : TI) (row : ToneRow) : ToneRow := row.trans (MulAction.toPerm g)

/-- The first halves of two row forms jointly exhaust all twelve pitches. -/
def HexachordalCombinatoriality (row other : ToneRow) : Prop :=
  firstHexachord other = secondHexachord row

theorem combinatorial_iff_compl (row other : ToneRow) :
    HexachordalCombinatoriality row other ↔ firstHexachord other = (firstHexachord row)ᶜ := by
  rw [HexachordalCombinatoriality, second_eq_compl]

/-- A row transform complements the first hexachord precisely when the two halves partition all PCs. -/
theorem transform_combinatorial_iff (row : ToneRow) (g : TI) :
    HexachordalCombinatoriality row (transform g row) ↔
      Disjoint (firstHexachord row) (firstHexachord (transform g row)) ∧
      firstHexachord row ∪ firstHexachord (transform g row) = Finset.univ := by
  rw [combinatorial_iff_compl]
  generalize firstHexachord row = a
  generalize firstHexachord (transform g row) = b
  constructor
  · rintro rfl
    exact ⟨disjoint_compl_right, by simp⟩
  · rintro ⟨hd, hu⟩
    ext x
    rw [Finset.mem_compl]
    constructor
    · exact fun hb ha => Finset.disjoint_left.mp hd ha hb
    · intro ha
      have hx : x ∈ a ∪ b := hu ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp hx).resolve_left ha

/-- The chromatic row and its transposition by a tritone are combinatorial. -/
theorem chromatic_T6_combinatorial :
    HexachordalCombinatoriality (Equiv.refl _) (transform (T 6) (Equiv.refl _)) := by
  unfold HexachordalCombinatoriality
  decide +kernel

end ToneRow
end Musiclib.Math.SetTheory
