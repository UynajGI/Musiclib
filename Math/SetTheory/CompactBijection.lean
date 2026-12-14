import Math.SetTheory.CompactSpectrum
import Math.SetTheory.CompactTests
import Mathlib.Analysis.LocallyConvex.SeparatingDual

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def coefficient (L : C(G, ℂ) →L[ℂ] ℂ) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun h := ⟨fun t ↦ L (rightShift t h), L.continuous.comp (continuous_rightShift h)⟩
  map_add' h k := by ext t; simp
  map_smul' c h := by ext t; simp

private theorem coefficient_stable (L : C(G, ℂ) →L[ℂ] ℂ) {V : Submodule ℂ C(G, ℂ)}
    (hv : RightStable V) : RightStable (V.map (coefficient L)) := by
  rintro g _ ⟨h, hh, rfl⟩
  refine ⟨_, hv g h hh, ?_⟩
  ext t
  change L (rightShift t (rightShift g h)) = L (rightShift (t * g) h)
  congr 1
  ext x
  exact congrArg h (mul_assoc x t g)

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure] {r s : G → ℂ}

theorem testMap_onto (hr : Integrable r μ) (hn : Nonsingular μ r)
    (V : Submodule ℂ C(G, ℂ)) [Module.Finite ℂ V] (hv : RightStable V) :
    V ≤ V.map (testMap μ hr) := by
  intro a ha
  let W := V.map (testMap μ hr)
  have : IsClosed (W : Set C(G, ℂ)) := W.closed_of_finiteDimensional
  by_contra h
  have hq : W.mkQL a ≠ 0 := fun he ↦ h ((Submodule.Quotient.mk_eq_zero W).mp he)
  obtain ⟨p, hp⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hq
  let L : C(G, ℂ) →L[ℂ] ℂ := p.comp W.mkQL
  have hne : V.map (coefficient L) ≠ ⊥ := by
    intro he
    have hz := Submodule.mem_map_of_mem (f := coefficient L) ha
    rw [he, Submodule.mem_bot] at hz
    have h1 : rightShift 1 a = a := by ext t; exact congrArg a (mul_one t)
    have hz1 : L (rightShift 1 a) = 0 := DFunLike.congr_fun hz 1
    rw [h1] at hz1
    exact hp hz1
  obtain ⟨f, hf, hfn⟩ := exists_mem_rightTranslationInvariantSubmodule_integral_ne_zero
    μ hr hn (V.map (coefficient L)) hne (coefficient_stable L hv)
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hf
  apply hfn
  change (∫ t, r t * L (rightShift t b) ∂μ) = 0
  rw [← testMap_integral μ hr L b]
  have hz : W.mkQL (testMap μ hr b) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.mem_map_of_mem hb)
  exact (congrArg p hz).trans (map_zero p)

omit [IsTopologicalGroup G] in
theorem zero_of_gram_zero (h : C(G, ℂ)) (hz : (∫ t, conj (h t) * h t ∂μ) = 0) :
    h = 0 := by
  have hi : Integrable (fun t ↦ ‖h t‖ ^ 2) μ :=
    (h.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (t : G) : conj (h t) * h t = ((‖h t‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [he, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  have ha := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg ‖h t‖) hi).mp hz
  have hb : (h : G → ℂ) =ᵐ[μ] 0 := by
    filter_upwards [ha] with t ht using by simpa using ht
  exact ContinuousMap.ext fun t ↦ congrFun (Measure.eq_of_ae_eq hb h.continuous continuous_const) t

def onTests (hr : Integrable r μ) : tests G →ₗ[ℂ] tests G where
  toFun a := ⟨testMap μ hr a, by
    obtain ⟨V, hf, hv, ha⟩ := mem_tests.mp a.property
    exact mem_tests.mpr ⟨V, hf, hv, testMap_mem μ hr V hv _ ha⟩⟩
  map_add' a b := Subtype.ext (map_add (testMap μ hr) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (testMap μ hr) c a.val)

omit [μ.IsHaarMeasure] in
theorem onTests_apply (hr : Integrable r μ) (a : tests G) (t : G) :
    (onTests μ hr a : C(G, ℂ)) t = moment μ r a t := testMap_apply μ hr a t

theorem onTests_bijective (hr : Integrable r μ) (hn : Nonsingular μ r) :
    Function.Bijective (onTests μ hr) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨V, hf, hv, h⟩ := mem_tests.mp a.property
    let F : V →ₗ[ℂ] V := (testMap μ hr).restrict (testMap_mem μ hr V hv)
    have hs : Function.Surjective F := by
      intro b
      obtain ⟨c, hc, he⟩ := Submodule.mem_map.mp (testMap_onto μ hr hn V hv b.property)
      exact ⟨⟨c, hc⟩, Subtype.ext he⟩
    have he : F ⟨a, h⟩ = F 0 := by
      rw [map_zero]
      exact Subtype.ext (congrArg (fun z : tests G ↦ z.val) ha)
    have hz := LinearMap.injective_iff_surjective.mpr hs he
    exact Subtype.ext (congrArg (fun z : V ↦ z.val) hz)
  · intro b
    obtain ⟨V, hf, hv, h⟩ := mem_tests.mp b.property
    obtain ⟨c, hc, he⟩ := Submodule.mem_map.mp (testMap_onto μ hr hn V hv h)
    exact ⟨⟨c, mem_tests.mpr ⟨V, hf, hv, hc⟩⟩, Subtype.ext he⟩

theorem onTests_bijective_of_correlation (hr : Integrable r μ) (hs : Integrable s μ)
    (hn : Nonsingular μ r) (e : correlation μ r =ᵐ[μ.prod μ] correlation μ s) :
    Function.Bijective (onTests μ hs) := by
  have hinj : Function.Injective (onTests μ hs) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hg := moment_gram_eq μ a a hr hs hn e
    have hz (t : G) : moment μ s a t = 0 := by
      rw [← onTests_apply μ hs a t, ha]
      rfl
    simp only [← onTests_apply μ hr, hz, mul_zero, integral_zero] at hg
    apply (onTests_bijective μ hr hn).1
    rw [map_zero]
    exact Subtype.ext (zero_of_gram_zero μ _ hg)
  refine ⟨hinj, ?_⟩
  intro b
  obtain ⟨V, hf, hv, h⟩ := mem_tests.mp b.property
  let F : V →ₗ[ℂ] V := (testMap μ hs).restrict (testMap_mem μ hs V hv)
  let j (x : V) : tests G := ⟨x.val, mem_tests.mpr ⟨V, hf, hv, x.property⟩⟩
  have hi : Function.Injective F := by
    intro x y he
    have hxy : onTests μ hs (j x) = onTests μ hs (j y) :=
      Subtype.ext (congrArg (fun z : V ↦ z.val) he)
    exact Subtype.ext (congrArg (fun z : tests G ↦ z.val) (hinj hxy))
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hi ⟨b, h⟩
  exact ⟨j a, Subtype.ext (congrArg (fun z : V ↦ z.val) ha)⟩

end Musiclib.Math.SetTheory.CompactTriple
