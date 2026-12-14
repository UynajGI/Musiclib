import Math.SetTheory.CompactTriple
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Star

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Module Filter
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def translateMap (g : G) (h : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x ↦ h (g⁻¹ * x), h.continuous.comp (continuous_const.mul continuous_id)⟩

private def Stable (V : Submodule ℂ C(G, ℂ)) :=
  ∀ g : G, ∀ h ∈ V, translateMap g h ∈ V

private def Simple (V : Submodule ℂ C(G, ℂ)) :=
  ∀ U : Submodule ℂ C(G, ℂ), U ≤ V → U ≠ ⊥ → Stable U → U = V

private theorem exists_simple (V : Submodule ℂ C(G, ℂ)) [FiniteDimensional ℂ V]
    (hne : V ≠ ⊥) (hV : Stable V) :
    ∃ U : Submodule ℂ C(G, ℂ), U ≤ V ∧ U ≠ ⊥ ∧ Stable U ∧ Simple U := by
  classical
  let P (n : ℕ) := ∃ U : Submodule ℂ C(G, ℂ),
    U ≤ V ∧ U ≠ ⊥ ∧ Stable U ∧ finrank ℂ U = n
  have hex : ∃ n, P n := ⟨_, V, le_rfl, hne, hV, rfl⟩
  obtain ⟨U, hUV, hU, hs, hd⟩ := Nat.find_spec hex
  refine ⟨U, hUV, hU, hs, ?_⟩
  intro W hWU hW hw
  have := Submodule.finiteDimensional_of_le hUV
  by_contra hneWU
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hWU hneWU)
  rw [hd] at hlt
  exact Nat.find_min hex hlt ⟨W, hWU.trans hUV, hW, hw, rfl⟩

private def action {V : Submodule ℂ C(G, ℂ)} (hV : Stable V) : G →* Module.End ℂ V where
  toFun g :=
    { toFun := fun h ↦ ⟨translateMap g h.val, hV g h.val h.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    ext h x
    change h.val ((1 : G)⁻¹ * x) = h.val x
    simp
  map_mul' := by
    intro g k
    ext h x
    change h.val ((g * k)⁻¹ * x) = h.val (k⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

omit [IsTopologicalGroup G] in
private theorem haar_basis (V : Submodule ℂ C(G, ℂ)) [FiniteDimensional ℂ V] :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ u v : V,
      ∑ i, conj (b.repr u i) * b.repr v i = ∫ x, v.val x * conj (u.val x) ∂μ := by
  let L := (ContinuousMap.toLp 2 μ ℂ (E := ℂ)).toLinearMap
  have hi : Function.Injective L := ContinuousMap.toLp_injective μ
  let e := V.equivMapOfInjective L hi
  let o := (stdOrthonormalBasis ℂ (V.map L)).reindex
    (finCongr e.finrank_eq.symm)
  let b := o.toBasis.map e.symm
  refine ⟨b, fun u v ↦ ?_⟩
  have hc (z : V) (i : Fin (finrank ℂ V)) : b.repr z i = ⟪o i, e z⟫_ℂ := by
    change o.toBasis.repr (e z) i = _
    rw [o.coe_toBasis_repr_apply, o.repr_apply_apply]
  simp_rw [hc, inner_conj_symm]
  rw [o.sum_inner_mul_inner]
  exact ContinuousMap.inner_toLp μ u.val v.val

variable {V : Submodule ℂ C(G, ℂ)} {d : ℕ}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem simple_coordinates (hV : Stable V) (hs : Simple V) (b : Basis (Fin d) ℂ V)
    (W : Submodule ℂ (Fin d → ℂ))
    (hw : ∀ g : G, ∀ v ∈ W, (LinearMap.toMatrix b b (action hV g)).mulVec v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let U := (W.comap b.equivFun.toLinearMap).map V.subtype
  have mem (v : V) : v.val ∈ U ↔ b.equivFun v ∈ W := by
    constructor
    · rintro ⟨w, h, e⟩
      exact (show w = v from Subtype.ext e) ▸ (show b.equivFun w ∈ W from h)
    · exact fun h ↦ ⟨v, h, rfl⟩
  have stable : Stable U := by
    rintro g _ ⟨v, hv, rfl⟩
    apply (mem (action hV g v)).mpr
    rw [Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b]
    exact hw g _ hv
  by_cases hz : U = ⊥
  · left
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v, rfl⟩ := b.equivFun.surjective x
    have hv := (mem v).mpr hx
    rw [hz, Submodule.mem_bot] at hv
    rw [show v = 0 from Subtype.ext hv, map_zero]
    exact Submodule.zero_mem _
  right
  have heq := hs U (by rintro _ ⟨v, _, rfl⟩; exact v.property) hz stable
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨v, rfl⟩ := b.equivFun.surjective x
  exact (mem v).mp (heq.symm ▸ v.property)

private theorem matrix_rep [FiniteDimensional ℂ V] (hne : V ≠ ⊥) (hV : Stable V)
    (hs : Simple V) (b : Basis (Fin (finrank ℂ V)) ℂ V)
    (hb : ∀ u v : V, ∑ i, conj (b.repr u i) * b.repr v i =
      ∫ x, v.val x * conj (u.val x) ∂μ) :
    ∃ D : Irreducible G (finrank ℂ V),
      ∀ g i j, D.matrix g i j = b.repr (action hV g (b j)) i := by
  have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr hne
  let D := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp (action hV)
  have entry (g : G) (i j) : D g i j = b.repr (action hV g (b j)) i :=
    LinearMap.toMatrixAlgEquiv_apply b _ i j
  refine ⟨⟨Module.finrank_pos, D, ?_, ?_, simple_coordinates hV hs b⟩, entry⟩
  · intro i j
    simp_rw [entry]
    have hc : Continuous (fun g ↦ action hV g (b j)) := by
      apply Continuous.subtype_mk
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (b j).val.continuous.comp (continuous_fst.inv.mul continuous_snd)
    exact (b.coord i).continuous_of_finiteDimensional.comp hc
  intro g
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, entry]
  rw [hb]
  have shift := integral_mul_left_eq_self (μ := μ)
    (fun x ↦ (b j).val x * conj ((b i).val x)) (g⁻¹)
  exact shift.trans ((hb (b i) (b j)).symm.trans (by
    simp [Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]))

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem eval_sum (b : Basis (Fin d) ℂ V) (v : V) :
    ∑ i, b.repr v i * (b i).val 1 = v.val 1 := by
  let e : V →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ h.val 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h := congrArg e (b.sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

private theorem simple_nonzero {r : G → ℂ} (hr : Integrable r μ) (hn : Nonsingular μ r)
    [FiniteDimensional ℂ V] (hne : V ≠ ⊥) (hV : Stable V) (hs : Simple V) :
    ∃ h ∈ V, (∫ t, r t * conj (h (t⁻¹)) ∂μ) ≠ 0 := by
  obtain ⟨b, hb⟩ := haar_basis μ V
  obtain ⟨D, hd⟩ := matrix_rep μ hne hV hs b hb
  let v := fun i ↦ conj ((b i).val 1)
  by_contra! vanish
  have hz : (fourier μ r D).mulVec v = 0 := by
    funext i
    let f (j : Fin (finrank ℂ V)) (t : G) := r t * conj (D.matrix t j i) * v j
    have hi (j) : Integrable (f j) μ := (integrable_entry μ D hr i j).mul_const _
    calc
      _ = ∫ t, ∑ j, f j t ∂μ := by
        rw [integral_finsetSum _ (fun j _ ↦ hi j)]
        simp only [Matrix.mulVec, dotProduct, f, fourier, Matrix.of_apply, integral_mul_const]
      _ = ∫ t, r t * conj ((b i).val (t⁻¹)) ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t ↦ ?_
        have he := eval_sum b (action hV t (b i))
        change _ = (b i).val (t⁻¹ * 1) at he
        rw [mul_one] at he
        simp only [← he, map_sum, map_mul, Finset.mul_sum, f, hd, v, mul_assoc]
      _ = _ := vanish _ (b i).property
  have hv : v = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr (hn _ D))
    (hz.trans (Matrix.mulVec_zero _).symm)
  have hzero (i) : (b i).val 1 = 0 := by
    simpa [v] using congrFun hv i
  obtain ⟨h, hh, hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply hnz
  ext x
  have he := eval_sum b (action hV (x⁻¹) ⟨h, hh⟩)
  change _ = h ((x⁻¹)⁻¹ * 1) at he
  simpa [hzero] using he.symm

theorem exists_mem_leftTranslationInvariantSubmodule_integral_ne_zero {r : G → ℂ}
    (hr : Integrable r μ) (hn : Nonsingular μ r) (V : Submodule ℂ C(G, ℂ))
    [FiniteDimensional ℂ V] (hne : V ≠ ⊥)
    (hV : ∀ g : G, ∀ h ∈ V,
      (⟨fun x ↦ h (g⁻¹ * x), h.continuous.comp (continuous_const.mul continuous_id)⟩ :
        C(G, ℂ)) ∈ V) :
    ∃ h ∈ V, (∫ t, r t * h (t⁻¹) ∂μ) ≠ 0 := by
  let e := (starLinearEquiv ℂ : C(G, ℂ) ≃ₗ⋆[ℂ] C(G, ℂ))
  let W := V.map e.toLinearMap
  let E := V.equivMapOfInjective e.toLinearMap e.injective
  have : FiniteDimensional ℂ W := Module.Finite.of_surjective E.toLinearMap E.surjective
  have hW : W ≠ ⊥ := (Submodule.map_ne_bot_iff (e := e)).mpr hne
  have hw : Stable W := by
    rintro g _ ⟨h, hh, rfl⟩
    exact ⟨translateMap g h, hV g h hh, rfl⟩
  obtain ⟨U, hUW, hU, hu, hs⟩ := exists_simple W hW hw
  have := Submodule.finiteDimensional_of_le hUW
  obtain ⟨h, hh, hv⟩ := simple_nonzero μ hr hn hU hu hs
  obtain ⟨f, hf, rfl⟩ := hUW hh
  refine ⟨f, hf, ?_⟩
  change (∫ t, r t * conj (conj (f (t⁻¹))) ∂μ) ≠ 0 at hv
  simpa only [starRingEnd_self_apply] using hv

private def inversionEquiv : C(G, ℂ) ≃ₗ[ℂ] C(G, ℂ) where
  toFun h := ⟨fun x ↦ h x⁻¹, h.continuous.comp continuous_inv⟩
  invFun h := ⟨fun x ↦ h x⁻¹, h.continuous.comp continuous_inv⟩
  left_inv h := by ext x; simp
  right_inv h := by ext x; simp
  map_add' h k := by ext x; rfl
  map_smul' a h := by ext x; rfl

private def rightTranslate (g : G) (h : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x ↦ h (x * g), h.continuous.comp (continuous_id.mul continuous_const)⟩

theorem exists_mem_rightTranslationInvariantSubmodule_integral_ne_zero {r : G → ℂ}
    (hr : Integrable r μ) (hn : Nonsingular μ r) (V : Submodule ℂ C(G, ℂ))
    [FiniteDimensional ℂ V] (hne : V ≠ ⊥)
    (hV : ∀ g : G, ∀ h ∈ V,
      (⟨fun x ↦ h (x * g), h.continuous.comp (continuous_id.mul continuous_const)⟩ :
        C(G, ℂ)) ∈ V) :
    ∃ h ∈ V, (∫ t, r t * h t ∂μ) ≠ 0 := by
  let e := inversionEquiv (G := G)
  let W := V.map e.toLinearMap
  let E := V.equivMapOfInjective e.toLinearMap e.injective
  have : FiniteDimensional ℂ W := Module.Finite.of_surjective E.toLinearMap E.surjective
  have hW : W ≠ ⊥ := (Submodule.map_ne_bot_iff (e := e)).mpr hne
  have hw : Stable W := by
    intro g w hw
    obtain ⟨h, hh, hEq⟩ := Submodule.mem_map.mp hw
    subst w
    change translateMap g (inversionEquiv h) ∈ V.map e.toLinearMap
    have htrans : translateMap g (inversionEquiv h) =
        inversionEquiv (rightTranslate g h) := by
      ext x
      simp [translateMap, inversionEquiv, rightTranslate]
    rw [htrans]
    exact Submodule.mem_map.mpr ⟨rightTranslate g h, hV g h hh, rfl⟩
  obtain ⟨f, hf, hz⟩ :=
    exists_mem_leftTranslationInvariantSubmodule_integral_ne_zero μ hr hn W hW hw
  obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hf
  refine ⟨h, hh, ?_⟩
  change (∫ t, r t * h ((t⁻¹)⁻¹) ∂μ) ≠ 0 at hz
  simpa only [inv_inv] using hz

end Musiclib.Math.SetTheory.CompactTriple
