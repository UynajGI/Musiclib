import Math.SetTheory.CompactMoments
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UrysohnsLemma

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory InnerProductSpace Module.End
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (μ : Measure G)

section Average
variable [IsFiniteMeasure μ] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (k : C(G, H))

private def covariance : H →L[ℂ] H := ∫ t, rankOne ℂ (k t) (k t) ∂μ

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [CompleteSpace H] in
private theorem continuous_rank : Continuous fun t ↦ rankOne ℂ (k t) (k t) := by
  simp only [rankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
    ((innerSL ℂ).continuous.comp k.continuous)).clm_apply k.continuous

private theorem compact_covariance : IsCompactOperator (covariance μ k) := by
  let K : Submodule ℂ (H →L[ℂ] H) := compactOperator (RingHom.id ℂ) H H
  have : IsClosed (K : Set (H →L[ℂ] H)) := isClosed_setOfPred_isCompactOperator
  have hr (t : G) : rankOne ℂ (k t) (k t) ∈ K := by
    exact (isCompactOperator_id.comp_clm (innerSL ℂ (k t))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (k t))
  let R : G → K := fun t ↦ ⟨_, hr t⟩
  have hR : Continuous R := (continuous_rank k).subtype_mk _
  have h := ContinuousLinearMap.integral_comp_comm (𝕜 := ℂ) (Fₗ := H →L[ℂ] H) K.subtypeL
    (hR.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
  change covariance μ k = K.subtypeL (∫ t, R t ∂μ) at h
  rw [h]
  exact (∫ t, R t ∂μ).property

private theorem covariance_apply (v : H) :
    covariance μ k v = ∫ t, rankOne ℂ (k t) (k t) v ∂μ :=
  ContinuousLinearMap.integral_apply ((continuous_rank k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) v

private theorem inner_covariance (u v : H) :
    ⟪u, covariance μ k v⟫_ℂ = ∫ t, ⟪u, k t⟫_ℂ * ⟪k t, v⟫_ℂ ∂μ := by
  have hi : Integrable (fun t ↦ rankOne ℂ (k t) (k t) v) μ :=
    ((continuous_rank k).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [covariance_apply, ← integral_inner hi]
  simp only [inner_right_rankOne_apply]

private theorem symmetric_covariance : (covariance μ k).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪covariance μ k u, v⟫_ℂ = ⟪u, covariance μ k v⟫_ℂ
  rw [← inner_conj_symm, inner_covariance, inner_covariance, ← integral_conj]
  simp only [map_mul, inner_conj_symm, mul_comm]

private theorem orthogonal_of_covariance_zero [μ.IsOpenPosMeasure] {v : H}
    (hv : covariance μ k v = 0) (t : G) : ⟪k t, v⟫_ℂ = 0 := by
  let q := fun s ↦ ‖⟪k s, v⟫_ℂ‖ ^ 2
  have hq : Continuous q := by unfold q; fun_prop
  have hi : ∫ s, q s ∂μ = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, ← integral_complex_ofReal]
    have h := inner_covariance μ k v v
    rw [hv, inner_zero_right] at h
    rw [h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [q]
    rw [← inner_conj_symm v (k s), Complex.conj_mul', Complex.ofReal_pow]
  have he := (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _)
    (hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hi
  have hz := congrFun (Measure.eq_of_ae_eq he hq continuous_const) t
  simpa [q] using hz

private theorem exists_separating_eigenvector [μ.IsOpenPosMeasure] {x y : G} (h : k x ≠ k y) :
    ∃ a : ℂ, a ≠ 0 ∧ ∃ v ∈ eigenspace (covariance μ k).toLinearMap a,
      ⟪k x, v⟫_ℂ ≠ ⟪k y, v⟫_ℂ := by
  by_contra! hn
  have he : (⨆ a, eigenspace (covariance μ k).toLinearMap a) ≤
      LinearMap.ker (innerSL ℂ (k x - k y)).toLinearMap := by
    refine iSup_le fun a v hv ↦ ?_
    change ⟪k x - k y, v⟫_ℂ = 0
    rw [inner_sub_left, sub_eq_zero]
    by_cases ha : a = 0
    · have hz : covariance μ k v = 0 := by
        exact (mem_eigenspace_iff.mp hv).trans (by rw [ha, zero_smul])
      rw [orthogonal_of_covariance_zero μ k hz, orthogonal_of_covariance_zero μ k hz]
    exact hn a ha v hv
  have hm : k x - k y ∈ (⨆ a, eigenspace (covariance μ k).toLinearMap a)ᗮ :=
    (Submodule.mem_orthogonal' _ _).mpr fun _ hv ↦ he hv
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (compact_covariance μ k) (symmetric_covariance μ k), Submodule.mem_bot] at hm
  exact h (sub_eq_zero.mp hm)

end Average

end Musiclib.Math.SetTheory.CompactTriple
