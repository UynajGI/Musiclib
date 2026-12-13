import Syntax.Language
import Math.Cognition.Projection

namespace Musiclib.Syntax.Bridges.Readings
open Musiclib.Core Musiclib.Cognition.InfoTheory Musiclib.Syntax.Functional
open Musiclib.Syntax.Functional.Examples

def tree (i : Fin 3) : Functional.Analysis :=
  if i = 0 then .event chordI else
    .join (if i = 1 then .left else .right) (.event chordI) (.event chordI)

def page (b : Bool) := if b then [chordI, chordI] else [chordI]

theorem pages (i : Fin 3) : (tree i).surface = page (scoreOf i) ∧
    Derives cMajor .tonic (tree i) := by
  apply (mem_analyses _ _ _ _).mp
  fin_cases i <;> decide +kernel

theorem distinct : tree 1 ≠ tree 2 ∧ (tree 1).surface = (tree 2).surface ∧
    page true ≠ page false := by decide +kernel

theorem threshold (p : Distribution (Fin 3)) :
    mode (p.push scoreOf) (scoreOf 0) ↔ p.prob 1 + p.prob 2 ≤ p.prob 0 := by
  have a : (p.push scoreOf).prob false = p.prob 0 := by
    norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf]
  have b : (p.push scoreOf).prob true = p.prob 1 + p.prob 2 := by
    norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf]
  change (∀ y, (p.push scoreOf).prob y ≤ (p.push scoreOf).prob false) ↔ _
  rw [a, ← b]
  exact ⟨fun h ↦ h true, fun h y ↦ by cases y; exact a.le; exact h⟩

theorem loss {α β : Type*} [Fintype α] [Fintype β] (p : Distribution α) (f : α → β) :
    (∑ y, (p.push f).prob y) = 1 ∧ entropy p - entropy (p.push f) = conditionalEntropy p f ∧
    (conditionalEntropy p f = 0 → ∀ x, 0 < p.prob x → (mode (p.push f) (f x) ↔ mode p x)) := by
  have e := entropy_chain p f
  exact ⟨(p.push f).total, by linarith, fun h x hx ↦ projected_mode p f x hx (by linarith)⟩

theorem reversal : mode readings 0 ∧ ¬ mode (readings.push scoreOf) (scoreOf 0) ∧
    (readings.push scoreOf).prob true = 7 / 12 ∧
    -Real.log (readings.prob 1) < -Real.log (readings.prob 2) ∧
    entropy (readings.push scoreOf) < entropy readings := by
  refine ⟨merged_readings.1, merged_readings.2.2.2.2, merged_readings.2.2.2.1,
    reading_costs.2, entropy_collision readings scoreOf (x := 2) (y := 1) ?_ ?_
      merged_readings.2.1.ne rfl⟩ <;> norm_num [readings]

end Musiclib.Syntax.Bridges.Readings
