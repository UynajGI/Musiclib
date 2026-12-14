import Math.SetTheory.CompactPairing
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def rightShift (g : G) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun h := ⟨fun t ↦ h (t * g), h.continuous.comp (continuous_id.mul continuous_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RightStable (V : Submodule ℂ C(G, ℂ)) : Prop :=
  ∀ g, ∀ h ∈ V, rightShift g h ∈ V

private theorem stable_sup {V W : Submodule ℂ C(G, ℂ)} (hv : RightStable V)
    (hw : RightStable W) : RightStable (V ⊔ W) := by
  intro g h hh
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hh
  exact Submodule.mem_sup.mpr ⟨_, hv g a ha, _, hw g b hb, rfl⟩

private theorem stable_mul {V W : Submodule ℂ C(G, ℂ)} (hv : RightStable V)
    (hw : RightStable W) : RightStable (V * W) := by
  intro g
  have h : V * W ≤ (V * W).comap (rightShift g) := by
    apply Submodule.mul_le.mpr
    exact fun a ha b hb ↦ Submodule.mul_mem_mul (hv g a ha) (hw g b hb)
  exact fun _ hx ↦ h hx

def tests (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    StarSubalgebra ℂ C(G, ℂ) where
  carrier := {h | ∃ V : Submodule ℂ C(G, ℂ), Module.Finite ℂ V ∧ RightStable V ∧ h ∈ V}
  add_mem' := by
    rintro a b ⟨V, fv, hv, ha⟩ ⟨W, fw, hw, hb⟩
    exact ⟨V ⊔ W, Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp fv).sup
      (Module.Finite.iff_fg.mp fw)), stable_sup hv hw, Submodule.mem_sup.mpr ⟨_, ha, _, hb, rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨V, fv, hv, ha⟩ ⟨W, fw, hw, hb⟩
    exact ⟨V * W, Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp fv).mul
      (Module.Finite.iff_fg.mp fw)), stable_mul hv hw, Submodule.mul_mem_mul ha hb⟩
  algebraMap_mem' z := by
    let f := algebraMap ℂ C(G, ℂ) z
    refine ⟨Submodule.span ℂ {f}, inferInstance, ?_, Submodule.subset_span (by simp [f])⟩
    intro g h hh
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  star_mem' := by
    rintro h ⟨V, fv, hv, hh⟩
    let e := (starLinearEquiv ℂ : C(G, ℂ) ≃ₗ⋆[ℂ] C(G, ℂ))
    let E := V.equivMapOfInjective e.toLinearMap e.injective
    refine ⟨V.map e.toLinearMap, Module.Finite.of_surjective E.toLinearMap E.surjective,
      ?_, h, hh, rfl⟩
    rintro g _ ⟨a, ha, rfl⟩
    exact ⟨_, hv g a ha, rfl⟩

theorem mem_tests {h : C(G, ℂ)} : h ∈ tests G ↔
    ∃ V : Submodule ℂ C(G, ℂ), Module.Finite ℂ V ∧ RightStable V ∧ h ∈ V := Iff.rfl

theorem continuous_rightShift (h : C(G, ℂ)) : Continuous fun g ↦ rightShift g h := by
  let f : C(G × G, ℂ) := ⟨fun p ↦ h (p.2 * p.1), by fun_prop⟩
  exact f.curry.continuous

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) {r : G → ℂ}

private theorem shift_integrable (hr : Integrable r μ) (h : C(G, ℂ)) :
    Integrable (fun t ↦ r t • rightShift t h) μ := by
  have hc := continuous_rightShift h
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hm := hc.stronglyMeasurable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hr.smul_bdd C hm.aestronglyMeasurable (Eventually.of_forall fun t ↦ hC t trivial)

def testMap (hr : Integrable r μ) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun h := ∫ t, r t • rightShift t h ∂μ
  map_add' h k := by
    simp only [map_add, smul_add]
    exact integral_add (shift_integrable μ hr h) (shift_integrable μ hr k)
  map_smul' c h := by
    simp only [map_smul, RingHom.id_apply]
    simp_rw [smul_comm _ c, integral_smul]

theorem testMap_integral (hr : Integrable r μ) (L : C(G, ℂ) →L[ℂ] ℂ) (h : C(G, ℂ)) :
    L (testMap μ hr h) = ∫ t, r t * L (rightShift t h) ∂μ := by
  change L (∫ t, r t • rightShift t h ∂μ) = _
  rw [← L.integral_comp_comm (shift_integrable μ hr h)]
  simp only [map_smul, smul_eq_mul]

theorem testMap_apply (hr : Integrable r μ) (h : C(G, ℂ)) (g : G) :
    testMap μ hr h g = moment μ r h g :=
  testMap_integral μ hr (ContinuousMap.evalCLM ℂ g) h

theorem testMap_mem (hr : Integrable r μ) (V : Submodule ℂ C(G, ℂ)) [Module.Finite ℂ V]
    (hv : RightStable V) (h : C(G, ℂ)) (hh : h ∈ V) : testMap μ hr h ∈ V := by
  have : IsClosed (V : Set C(G, ℂ)) := V.closed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero V).mp
  change V.mkQL (∫ t, r t • rightShift t h ∂μ) = 0
  rw [← V.mkQL.integral_comp_comm (shift_integrable μ hr h)]
  have hz (t : G) : V.mkQL (r t • rightShift t h) = 0 :=
    (Submodule.Quotient.mk_eq_zero V).mpr (V.smul_mem _ (hv t h hh))
  simp only [hz, integral_zero]

end Musiclib.Math.SetTheory.CompactTriple
