import Math.SetTheory.CompactPairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

private def clip (z : ℂ) : ℂ := ↑(min ‖z‖ 1)

private theorem continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

private theorem norm_clip (z : ℂ) : ‖clip z‖ ≤ 1 := by
  rw [clip, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (le_min (norm_nonneg z) zero_le_one)]
  exact min_le_right _ _

theorem ae_eq_of_continuous_tests {r s : G → ℂ} (hr : Integrable r μ)
    (hs : Integrable s μ) (he : ∀ h : C(G, ℂ),
      (∫ t, r t * h t ∂μ) = ∫ t, s t * h t ∂μ) : r =ᵐ[μ] s := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq r s hr hs
  intro S hS _
  obtain ⟨u, hu⟩ := continuous_approximation μ ((integrable_const (1 : ℂ)).indicator hS)
  let v (n : ℕ) : C(G, ℂ) := ⟨fun x ↦ clip (u n x), continuous_clip.comp (u n).continuous⟩
  have lim (f : G → ℂ) (hf : Integrable f μ) :
      Tendsto (fun n ↦ ∫ t, f t * v n t ∂μ) atTop (𝓝 (∫ t in S, f t ∂μ)) := by
    rw [← integral_indicator hS]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun n ↦ hf.aestronglyMeasurable.mul (v n).continuous.aestronglyMeasurable)
      hf.norm (fun n ↦ Eventually.of_forall fun t ↦ ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_clip _)
    · filter_upwards [hu] with x hx
      have h := (tendsto_const_nhds (x := f x)).mul (continuous_clip.continuousAt.tendsto.comp hx)
      by_cases hxS : x ∈ S
      · simpa [hxS, Function.comp_def, v, clip] using h
      · simpa [hxS, Function.comp_def, v, clip] using h
  exact tendsto_nhds_unique ((lim r hr).congr (fun n ↦ he (v n))) (lim s hs)

omit [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem continuous_test_integral {r : G → ℂ} (hr : Integrable r μ) :
    Continuous (fun h : C(G, ℂ) ↦ ∫ t, r t * h t ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_of_dominated (F := fun h : C(G, ℂ) ↦ fun t ↦ r t * h t)
    (bound := fun t ↦ ‖r t‖ * (‖a‖ + 1))
  · exact Eventually.of_forall fun h ↦ hr.aestronglyMeasurable.mul h.continuous.aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖a‖))] with h hh
    refine Eventually.of_forall fun t ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((h.norm_coe_le_norm t).trans (le_of_lt hh)) (norm_nonneg _)
  · exact hr.norm.mul_const _
  · refine Eventually.of_forall fun t ↦ ?_
    have hc : Continuous (fun h : C(G, ℂ) ↦ r t * h t) := by fun_prop
    exact hc.continuousAt

theorem ae_eq_of_separating_tests [T2Space G] {r s : G → ℂ} (hr : Integrable r μ)
    (hs : Integrable s μ) (A : StarSubalgebra ℂ C(G, ℂ)) (hA : A.SeparatesPoints)
    (he : ∀ h ∈ A, (∫ t, r t * h t ∂μ) = ∫ t, s t * h t ∂μ) : r =ᵐ[μ] s := by
  have eq : Set.EqOn (fun h : C(G, ℂ) ↦ ∫ t, r t * h t ∂μ)
      (fun h : C(G, ℂ) ↦ ∫ t, s t * h t ∂μ) (A : Set C(G, ℂ)) := fun h hh ↦ he h hh
  apply ae_eq_of_continuous_tests μ hr hs
  intro h
  apply eq.closure (continuous_test_integral μ hr) (continuous_test_integral μ hs)
  change h ∈ A.topologicalClosure
  rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA]
  exact StarSubalgebra.mem_top

theorem translate_of_moment_point [T2Space G] {r s : G → ℂ} (hr : Integrable r μ)
    (hs : Integrable s μ) (A : StarSubalgebra ℂ C(G, ℂ)) (hA : A.SeparatesPoints)
    (x : G) (he : ∀ h ∈ A, moment μ s h 1 = moment μ r h x) : Translate μ r s := by
  refine ⟨x⁻¹, ae_eq_of_separating_tests μ hs (hr.comp_mul_left _) A hA ?_⟩
  intro h hh
  rw [← integral_mul_left_eq_self (μ := μ) (fun t ↦ r (x⁻¹ * t) * h t) x]
  simpa only [moment, one_mul, inv_mul_cancel_left] using he h hh

end Musiclib.Math.SetTheory.CompactTriple
