import Lean
import Math.Cognition.InfoTheory

open Musiclib.Cognition.InfoTheory

abbrev PaperClaim : Prop := ∀ (α : Type) [Fintype α] [Nonempty α] (p : Distribution α),
  (0 ≤ entropy p ∧ entropy p ≤ Real.logb 2 (Fintype.card α)) ∧
    entropy (uniform α) = Real.logb 2 (Fintype.card α)

theorem uniform_value (α : Type) [Fintype α] [Nonempty α] :
    entropy (uniform α) = Real.logb 2 (Fintype.card α) := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [entropy,uniform,Real.log_inv,Real.logb,hc]
