import Math.Expectation.Prediction

noncomputable section
namespace Musiclib.Expectation.FibreWeights
open Musiclib.Cognition.Ensemble Musiclib.Cognition.InfoTheory Real Filter Topology
open scoped Classical

variable {α β : Type*} [Fintype α] [Fintype β]

variable (m : Model α) (t : Temperature) (hm : ∃ x, m.allowed x)

def weight (f : α → β) (y : β) :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), m.weight t x

theorem projected (f : α → β) (y : β) :
    ((m.law t hm).push f).prob y = weight m t f y / m.partition t := by
  simp only [Distribution.push, Model.law, weight, ← Finset.sum_filter, Finset.sum_div]

theorem projection_iff (s : Model β) (hs : ∃ y, s.allowed y) (f : α → β) :
    (m.law t hm).push f = s.law t hs ↔
    ∀ y, weight m t f y * s.partition t = s.weight t y * m.partition t := by
  have a := ((m.partition_pos t).mpr hm).ne'
  have b := ((s.partition_pos t).mpr hs).ne'
  constructor
  · intro h y
    apply (div_eq_div_iff a b).mp
    rw [← projected m t hm, h]
    rfl
  · intro h
    apply Distribution.ext
    funext y
    rw [projected m t hm]
    exact (div_eq_div_iff a b).mpr (h y)

theorem support_iff (f : α → β) (y : β) :
    0 < ((m.law t hm).push f).prob y ↔ ∃ x, f x = y ∧ m.allowed x := by
  simp only [Distribution.push_pos, m.support t hm]

include hm in
theorem minimum_exists : ∃ a, m.allowed a ∧ ∀ x, m.allowed x → m.energy a ≤ m.energy x := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨a, ha, best⟩ := Finset.exists_min_image (Finset.univ.filter m.allowed) m.energy
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  exact ⟨a, (Finset.mem_filter.mp ha).2,
    fun y hy ↦ best y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)⟩

theorem cooling_projection (f : α → β) :
    ∃ a, m.allowed a ∧ (∀ x, m.allowed x → m.energy a ≤ m.energy x) ∧
    ∀ y, Tendsto (fun u : Temperature ↦ ((m.law u hm).push f).prob y)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 (((m.winners a).filter (fun x ↦ f x = y)).card / ((m.winners a).card : ℝ))) := by
  obtain ⟨a, ha, best⟩ := minimum_exists m hm
  refine ⟨a, ha, best, fun y ↦ ?_⟩
  let fibre := Finset.univ.filter (fun x ↦ f x = y)
  have h := tendsto_finsetSum fibre (fun x _ ↦ m.zero_temperature hm a ha best x)
  have e : fibre.filter (fun x ↦ x ∈ m.winners a) =
      (m.winners a).filter (fun x ↦ f x = y) := by
    ext x
    simp [fibre, and_comm]
  rw [← Finset.sum_div, ← Finset.sum_filter, e] at h
  simpa [Distribution.push, ← Finset.sum_filter, fibre] using h

def costs (p : Distribution α) : Model α := ⟨fun x ↦ 0 < p.prob x, fun x ↦ -log (p.prob x)⟩

def unitTemp : Temperature := ⟨1, one_pos⟩

theorem recovered (p : Distribution α) (h : ∃ x, (costs p).allowed x) :
    (costs p).law unitTemp h = p := by
  have point (x : α) : (costs p).weight unitTemp x = p.prob x := by
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · simp [Model.weight, costs, ← hx]
    · simp [Model.weight, costs, hx, unitTemp, exp_log hx]
  apply Distribution.ext
  funext x
  simp only [Model.law, Model.partition, point, p.total, div_one]

open Prediction in
theorem melody_reversal :
    let p := (costs readings).law unitTemp ⟨0, by norm_num [costs, readings]⟩
    tree 1 ≠ tree 2 ∧ melody (tree 1) = melody (tree 2) ∧
    (∀ i, scoreOf i = decide (melody (tree i) = [60,62,64])) ∧
    (costs readings).energy 0 < (costs readings).energy 1 ∧
    (costs readings).energy 1 < (costs readings).energy 2 ∧
    mode p 0 ∧ ¬ mode (p.push scoreOf) (scoreOf 0) ∧ (p.push scoreOf).prob true = 7 / 12 := by
  dsimp only
  rw [recovered]
  exact ⟨ambiguous.1, ambiguous.2.1, ambiguous.2.2.1, reading_costs.1, reading_costs.2,
    merged_readings.1, merged_readings.2.2.2.2, merged_readings.2.2.2.1⟩

end Musiclib.Expectation.FibreWeights
