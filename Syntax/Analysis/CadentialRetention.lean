import Syntax.Analysis.RuleCriteria

namespace Musiclib.Syntax.Analysis.GTTM.Retention
open Musiclib.Core

structure Pair where
  first : Attack
  last : Attack
  deriving DecidableEq

def retain (l r : Tree) : Pair := ⟨l.head, r.head⟩

def positions (l r : Tree) : ℕ × ℕ :=
  (headPosition l, l.surface.length + headPosition r)

theorem origins (s : HeadSide) (l r : Tree) :
    let xs := (MusicTree.join s l r).surface
    let ij := positions l r
    ij.1 < ij.2 ∧ xs[ij.1]? = some (retain l r).first ∧ xs[ij.2]? = some (retain l r).last := by
  have h := (List.getElem?_eq_some_iff.mp (head_at_position l)).choose
  exact ⟨lt_of_lt_of_le h (Nat.le_add_right _ _),
    head_at_position (.join .left l r), head_at_position (.join .right l r)⟩

theorem accounts_for_surface (l r : Tree) :
    ((retain l r).first :: (retain l r).last :: ((branches l ++ branches r).map Branch.child)).Perm
      (l.surface ++ r.surface) := by
  rw [List.map_append]
  exact (List.perm_middle.symm.cons _).trans ((head_and_children l).append (head_and_children r))

theorem final_iff (s : HeadSide) (l r : Tree) :
    TSRPR9 (.join s l r) ↔ s = .right ∧ TSRPR9 r := by
  have hl := (List.getElem?_eq_some_iff.mp (head_at_position l)).choose
  have hr := (List.getElem?_eq_some_iff.mp (head_at_position r)).choose
  cases s <;> simp [TSRPR9, headPosition, MusicTree.surface, List.length_append] <;> omega

theorem single_head_loss {a b c : Attack} (hne : a ≠ b) (accepts : Pair → Prop)
    (ha : accepts ⟨a, c⟩) (hb : accepts ⟨b, c⟩) :
    ¬ ∃ read : List Attack → Attack → Pair, ∀ (s : HeadSide) (l r : Tree),
      accepts (retain l r) → TSRPR9 (.join s l r) →
      read (MusicTree.join s l r).surface (MusicTree.join s l r).head = retain l r := by
  rintro ⟨read, h⟩
  have left := h .right (.join .left (.event a) (.event b)) (.event c) ha rfl
  have right := h .right (.join .right (.event a) (.event b)) (.event c) hb rfl
  exact hne (congrArg Pair.first (left.symm.trans right))

namespace Example
open Musiclib.Syntax.Analysis.GTTM.Example

def authentic (p : Pair) : Prop :=
  p.first.root = 7 ∧ p.last.root = 0 ∧ p.first.tick < p.last.tick

theorem closing_pair :
    cadence ∈ spans timeTree ∧ TSRPR9 cadence ∧
    authentic (retain (.event dominant) (.event closing)) ∧
    positions (.event dominant) (.event closing) = (0, 1) := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (whole_span cadence))
  · exact ⟨rfl, rfl, by decide⟩

theorem repeated_dominant :
    ¬ ∃ read : List Attack → Attack → Pair, ∀ (s : HeadSide) (l r : Tree),
      authentic (retain l r) → TSRPR9 (.join s l r) →
      read (MusicTree.join s l r).surface (MusicTree.join s l r).head = retain l r := by
  apply single_head_loss (a := { dominant with tick := 2 }) (b := dominant) (c := closing)
  · decide +kernel
  · exact ⟨rfl, rfl, by decide⟩
  · exact closing_pair.2.2.1

end Example
end Musiclib.Syntax.Analysis.GTTM.Retention
