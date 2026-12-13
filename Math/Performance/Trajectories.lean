import Math.Performance.VectorField
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
namespace Musiclib.Performance.Trajectories
open Set Filter Topology
open scoped NNReal

abbrev Curve := ℝ → EventSpace
abbrev Control := ℝ → EventSpace → EventSpace

def Solves (v : Control) (γ : Curve) := ∀ t, HasDerivAt γ (v t (γ t)) t

theorem positive_local {v : EventSpace → EventSpace} {x : EventSpace}
    (hv : ContDiffAt ℝ 1 v x) (hx : 0 < x.2.2.1) (a : ℝ) :
    ∃ γ : Curve, γ a = x ∧ ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (a - ε) (a + ε),
      HasDerivAt γ (v (γ t)) t ∧ 0 < (γ t).2.2.1 := by
  obtain ⟨γ, ha, r, hr, h⟩ :=
    hv.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  have hi : a ∈ Ioo (a - r) (a + r) := ⟨by linarith, by linarith⟩
  have hc : ContinuousAt (fun t ↦ (γ t).2.2.1) a := (h a hi).continuousAt.snd.snd.fst
  have hp : 0 < (γ a).2.2.1 := ha.symm ▸ hx
  obtain ⟨δ, hd, hg⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (lt_mem_nhds hp))
  refine ⟨γ, ha, min r δ, lt_min hr hd, ?_⟩
  rintro t ⟨lo, hi⟩
  refine ⟨h t ⟨by linarith [min_le_left r δ], by linarith [min_le_left r δ]⟩, hg ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_right r δ]

variable {v : Control} {K L : ℝ≥0}

theorem same_sample (lip : ∀ t, LipschitzWith K (v t)) {γ η : Curve} (g : Solves v γ)
    (h : Solves v η) {a : ℝ} (e : γ a = η a) : γ = η :=
  ODE_solution_unique_univ (s := fun _ ↦ univ) (v := v)
    (fun t ↦ (lip t).lipschitzOnWith) (fun t ↦ ⟨g t, mem_univ _⟩)
    (fun t ↦ ⟨h t, mem_univ _⟩) e

private theorem window (lip : ∀ t, LipschitzWith K (v t))
    (cont : ∀ x, Continuous (fun t ↦ v t x)) (bound : ∀ t x, ‖v t x‖ ≤ L)
    (x : EventSpace) (r : ℝ≥0) :
    ∃ γ : Curve, γ 0 = x ∧ ∀ t : ℝ, |t| < r → HasDerivAt γ (v t (γ t)) t := by
  let a : Icc (-(r : ℝ)) (r : ℝ) := ⟨0, neg_nonpos.mpr r.2, r.2⟩
  have h : IsPicardLindelof v a x (L * r) 0 L K := by
    refine ⟨fun t _ ↦ (lip t).lipschitzOnWith, fun y _ ↦ (cont y).continuousOn,
      fun t _ y _ ↦ bound t y, ?_⟩
    simp [a]
  obtain ⟨γ, hγ, dγ⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ, hγ, ?_⟩
  intro t ht
  obtain ⟨lo, hi⟩ := abs_lt.mp ht
  exact (dγ t ⟨lo.le, hi.le⟩).hasDerivAt (Icc_mem_nhds lo hi)

private theorem overlap (lip : ∀ t, LipschitzWith K (v t))
    (F : ℝ≥0 → Curve) (start : ∀ r, F r 0 = F 0 0)
    (sol : ∀ r : ℝ≥0, ∀ t : ℝ, |t| < r → HasDerivAt (F r) (v t (F r t)) t)
    (r s : ℝ≥0) (t : ℝ) (hr : |t| < r) (hs : |t| < s) : F r t = F s t := by
  let m := min (r : ℝ) (s : ℝ)
  have hm : |t| < m := lt_min hr hs
  have pos := (abs_nonneg t).trans_lt hm
  have hi : (0 : ℝ) ∈ Ioo (-m) m := ⟨neg_lt_zero.mpr pos, pos⟩
  have h := ODE_solution_unique_of_mem_Ioo (v := v) (f := F r) (g := F s)
    (s := fun _ ↦ univ) (fun u _ ↦ (lip u).lipschitzOnWith) hi
    (fun u hu ↦ ⟨sol r u ((abs_lt.mpr hu).trans_le (min_le_left _ _)), mem_univ _⟩)
    (fun u hu ↦ ⟨sol s u ((abs_lt.mpr hu).trans_le (min_le_right _ _)), mem_univ _⟩)
    ((start r).trans (start s).symm)
  exact h (abs_lt.mp hm)

theorem global_solution (lip : ∀ t, LipschitzWith K (v t))
    (cont : ∀ x, Continuous (fun t ↦ v t x)) (bound : ∀ t x, ‖v t x‖ ≤ L)
    (x : EventSpace) : ∃! γ : Curve, γ 0 = x ∧ Solves v γ := by
  choose F start sol using window lip cont bound x
  let radius : ℝ → ℝ≥0 := fun t ↦ ⟨|t| + 1, by positivity⟩
  have inside (t : ℝ) : |t| < radius t := lt_add_one _
  let γ : Curve := fun t ↦ F (radius t) t
  have init : γ 0 = x := start _
  have g : Solves v γ := by
    intro t
    apply (sol (radius t) t (inside t)).congr_of_eventuallyEq
    obtain ⟨lo, hi⟩ := abs_lt.mp (inside t)
    filter_upwards [Ioo_mem_nhds lo hi] with u hu
    exact overlap lip F (fun r ↦ (start r).trans (start 0).symm) sol _ _ u
      (inside u) (abs_lt.mpr hu)
  exact ⟨γ, ⟨init, g⟩, fun _ h ↦ same_sample lip h.2 g (h.1.trans init.symm)⟩

theorem commute_iff (φ : Flow ℝ EventSpace) (u : EventSpace → EventSpace)
    (lip : LipschitzWith K u) (flow : ∀ x t, HasDerivAt (fun s ↦ φ s x) (u (φ t x)) t)
    (g : EventSpace → EventSpace) (A : EventSpace → EventSpace →L[ℝ] EventSpace)
    (reg : ∀ x, HasFDerivAt g (A x) x) :
    (∀ t, Function.Commute g (φ t)) ↔ ∀ x, A x (u x) = u (g x) := by
  constructor
  · intro h x
    have e : g ∘ (fun s ↦ φ s x) = (fun s ↦ φ s (g x)) := funext fun t ↦ h t x
    have d := (reg (φ 0 x)).comp_hasDerivAt 0 (flow x 0)
    rw [e] at d
    simpa only [Flow.map_zero_apply] using d.unique (flow (g x) 0)
  · intro h t x
    have hg : Solves (fun _ ↦ u) (g ∘ (fun s ↦ φ s x)) := by
      intro r
      have d := (reg (φ r x)).comp_hasDerivAt r (flow x r)
      rw [h] at d
      exact d
    have he : (g ∘ (fun s ↦ φ s x)) 0 = φ 0 (g x) := by simp
    exact congrFun (same_sample (fun _ ↦ lip) hg (flow (g x)) he) t

end Musiclib.Performance.Trajectories
