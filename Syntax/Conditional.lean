import Syntax.FiniteSynthesis
import Math.Cognition.Ensemble

/-! # 模板中可行乐谱的条件分布

按候选去重。模板族名称与分段也是候选的一部分，投影到乐谱后可能重合。
-/

noncomputable section
namespace Musiclib.Syntax.FiniteSynthesis.Problem
open Musiclib.Core Musiclib.Cognition.Ensemble

variable (p : Problem)

abbrev Choice := ↥p.domain.toFinset

theorem member (c : p.Choice) : c.val ∈ p.domain := List.mem_toFinset.mp c.property

def ensemble : Model p.Choice := ⟨fun c ↦ p.Feasible c.val, fun c ↦ p.realCost c.val⟩

theorem exists_choice : (∃ c, p.ensemble.allowed c) ↔ ∃ c ∈ p.domain, p.Feasible c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.val, p.member c, hc⟩
  · rintro ⟨c, h, hc⟩
    exact ⟨⟨c, List.mem_toFinset.mpr h⟩, hc⟩

theorem impossible_iff (t : Temperature) :
    p.ensemble.partition t = 0 ↔ ¬ ∃ c ∈ p.domain, p.Feasible c := by
  rw [← p.exists_choice, ← p.ensemble.partition_pos t, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h
    (Finset.sum_nonneg (fun c _ ↦ p.ensemble.weight_nonneg t c))⟩

private theorem le_iff (x y : p.Choice) :
    p.ensemble.energy x ≤ p.ensemble.energy y ↔ p.cost x.val ≤ p.cost y.val := by
  change p.realCost _ ≤ p.realCost _ ↔ _
  rw [realCost_eq, realCost_eq, Rat.cast_le]
  rfl

theorem mode_iff_optimal (t : Temperature) (h : ∃ c, p.ensemble.allowed c) (c : p.Choice) :
    (∀ d, (p.ensemble.law t h).prob d ≤ (p.ensemble.law t h).prob c) ↔ p.Optimal c.val := by
  constructor
  · intro hm
    obtain ⟨x, hx⟩ := h
    have hc := (p.ensemble.support t ⟨x, hx⟩ c).mp
      (lt_of_lt_of_le ((p.ensemble.support t ⟨x, hx⟩ x).mpr hx) (hm x))
    have best := (p.ensemble.modal_iff t ⟨x, hx⟩ c hc).mp hm
    refine ⟨p.member c, hc, ?_⟩
    intro y hy hf
    let d : p.Choice := ⟨y, List.mem_toFinset.mpr hy⟩
    exact (p.le_iff c d).mp (best d hf)
  · rintro ⟨_, hc, hbest⟩
    apply (p.ensemble.modal_iff t h c hc).mpr
    exact fun d hd ↦ (p.le_iff c d).mpr (hbest _ (p.member d) hd)

end Musiclib.Syntax.FiniteSynthesis.Problem
