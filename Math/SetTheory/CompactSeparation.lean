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

omit [CompleteSpace H] in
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

variable [Group G] [IsTopologicalGroup G] [μ.IsHaarMeasure]

section Coefficients
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (k : C(G, H))

private theorem covariance_commute (U : H →ₗᵢ[ℂ] H) (g : G) (hg : ∀ t, U (k t) = k (t * g))
    (v : H) : covariance μ k (U v) = U (covariance μ k v) := by
  have : μ.IsMulRightInvariant := right_invariant μ
  rw [covariance_apply, covariance_apply, ← U.integral_comp_comm,
    ← integral_mul_right_eq_self (fun t ↦ rankOne ℂ (k t) (k t) (U v)) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [← hg, rankOne_apply, U.inner_map_map, map_smul]

private def coefficient : H →ₗ[ℂ] C(G, ℂ) where
  toFun v := ⟨fun t ↦ ⟪k t, v⟫_ℂ, k.continuous.inner continuous_const⟩
  map_add' u v := ContinuousMap.ext fun t ↦ inner_add_right (k t) u v
  map_smul' a v := ContinuousMap.ext fun t ↦ inner_smul_right (k t) v a

include μ in
private theorem coefficient_separation (U : G → H →ₗᵢ[ℂ] H)
    (hU : ∀ g t, U g (k t) = k (t * g)) {x y : G} (h : k x ≠ k y) :
    ∃ V : Submodule ℂ C(G, ℂ), Module.Finite ℂ V ∧
      (∀ g : G, ∀ f ∈ V, (⟨fun t ↦ f (t * g), f.continuous.comp
        (continuous_id.mul continuous_const)⟩ : C(G, ℂ)) ∈ V) ∧ ∃ f ∈ V, f x ≠ f y := by
  obtain ⟨a, ha, v, hv, hn⟩ := exists_separating_eigenvector μ k h
  let W := eigenspace (covariance μ k).toLinearMap a
  have : Module.Finite ℂ W :=
    ContinuousLinearMap.finite_dimensional_eigenspace (compact_covariance μ k) a ha
  refine ⟨W.map (coefficient k), Module.Finite.map W _, ?_, coefficient k v, ⟨v, hv, rfl⟩, hn⟩
  rintro g _ ⟨w, hw, rfl⟩
  refine ⟨U g⁻¹ w, ?_, ?_⟩
  · have he : covariance μ k w = a • w := mem_eigenspace_iff.mp hw
    apply mem_eigenspace_iff.mpr
    change covariance μ k (U g⁻¹ w) = a • U g⁻¹ w
    rw [covariance_commute μ k _ _ (hU g⁻¹), he, map_smul]
  · ext t
    change ⟪k t, U g⁻¹ w⟫_ℂ = ⟪k (t * g), w⟫_ℂ
    rw [← (U g⁻¹).inner_map_map (k (t * g)) w, hU, mul_inv_cancel_right]

end Coefficients

private def shiftL2 (g : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ g)

include μ in
theorem separation [T2Space G] (x y : G) (h : x ≠ y) :
    ∃ V : Submodule ℂ C(G, ℂ), Module.Finite ℂ V ∧
      (∀ g : G, ∀ f ∈ V, (⟨fun t ↦ f (t * g), f.continuous.comp
        (continuous_id.mul continuous_const)⟩ : C(G, ℂ)) ∈ V) ∧ ∃ f ∈ V, f x ≠ f y := by
  obtain ⟨f, hx, hy, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr h)
  let b : C(G × G, ℂ) := ⟨fun p ↦ f (p.1 * p.2),
    Complex.continuous_ofReal.comp (f.continuous.comp continuous_mul)⟩
  let k : C(G, Lp ℂ 2 μ) := ⟨fun t ↦ ContinuousMap.toLp 2 μ ℂ (b.curry t),
    (ContinuousMap.toLp 2 μ ℂ).continuous.comp b.curry.continuous⟩
  apply coefficient_separation μ k (shiftL2 μ)
  · intro g t
    have hm := measurePreserving_mul_left μ g
    have he (s : G) : (k s : G → ℂ) =ᵐ[μ] b.curry s := ContinuousMap.coeFn_toLp μ _
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving (k t) hm).trans
      ((hm.quasiMeasurePreserving.ae_eq_comp (he t)).trans ?_)
    refine Filter.EventuallyEq.trans ?_ (he (t * g)).symm
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change (f (t * (g * u)) : ℂ) = f (t * g * u)
    rw [mul_assoc]
  · intro he
    have hb : b.curry x = b.curry y := ContinuousMap.toLp_injective μ (p := 2) (𝕜 := ℂ) he
    have hf := DFunLike.congr_fun hb 1
    change (f (x * 1) : ℂ) = f (y * 1) at hf
    have fx : f x = 0 := hx (Set.mem_singleton x)
    have fy : f y = 1 := hy (Set.mem_singleton y)
    simp [fx, fy] at hf

end Musiclib.Math.SetTheory.CompactTriple
