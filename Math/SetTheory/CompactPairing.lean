import Math.SetTheory.CompactMoments

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

private theorem weighted_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ξ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    (f : X → Y → ℂ) (p : Y → ℂ) (hf : Integrable (Function.uncurry f) (ν.prod ξ))
    (hp : AEStronglyMeasurable p ξ) {C : ℝ} (hc : ∀ y, ‖p y‖ ≤ C) :
    (∫ y, (∫ x, f x y ∂ν) * p y ∂ξ) = ∫ x, ∫ y, f x y * p y ∂ξ ∂ν := by
  simp_rw [← integral_mul_const]
  exact (integral_integral_swap (f := fun x y ↦ f x y * p y)
    (hf.mul_bdd hp.comp_snd (Eventually.of_forall fun z ↦ hc z.2))).symm

variable (h k l : C(G, ℂ))

private theorem test_kernel_measurable :
    Measurable (Function.uncurry (kernel h k l)) := by
  have hm (a : C(G, ℂ)) : Measurable (fun p : G × G ↦ a (p.1 * p.2)) :=
    HasCompactSupport.measurable_of_prod (a.continuous.comp continuous_mul)
      (HasCompactSupport.of_compactSpace _)
  unfold Function.uncurry kernel
  exact (h.continuous.star.measurable.comp measurable_fst).mul
    (((hm k).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hm l).comp (measurable_fst.prodMk measurable_snd.snd)))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem test_kernel_bound : ∃ C : ℝ, ∀ x w, ‖kernel h k l x w‖ ≤ C := by
  have hc : Continuous (Function.uncurry (kernel h k l)) := by
    unfold Function.uncurry kernel
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun x w ↦ hC (x,w) (Set.mem_univ _)⟩

private theorem kernel_pair_swap {q : G → ℂ} (hq : Integrable q μ)
    (hm : Measurable (fun p : G × G ↦ q (p.1 * p.2))) :
    (∫ w, correlation μ q w * (∫ x, kernel h k l x w ∂μ) ∂μ.prod μ) =
      ∫ g, ∫ x, ∫ w, kernel q q q g w * kernel h k l x w ∂μ.prod μ ∂μ ∂μ := by
  have hk := kernel_integrable μ hq hq hq hm hm
  obtain ⟨C, hC⟩ := test_kernel_bound h k l
  have hb (w : G × G) : ‖∫ x, kernel h k l x w ∂μ‖ ≤ ∫ _ : G, C ∂μ := by
    apply norm_integral_le_of_norm_le (integrable_const C)
    exact Eventually.of_forall fun x ↦ hC x w
  have hp : AEStronglyMeasurable (fun w ↦ ∫ x, kernel h k l x w ∂μ) (μ.prod μ) :=
    (test_kernel_measurable h k l).stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have eq : correlation μ q = fun w ↦ ∫ g, kernel q q q g w ∂μ := by
    funext w
    simp only [correlation, kernel, mul_assoc]
  rw [eq, weighted_swap _ _ hk hp hb]
  apply integral_congr_ae
  refine Eventually.of_forall fun g ↦ ?_
  have hi : Integrable (kernel q q q g) (μ.prod μ) :=
    ((hq.comp_mul_left g).mul_prod (hq.comp_mul_left g)).const_mul (conj (q g))
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap (f := fun x w ↦ kernel q q q g w * kernel h k l x w)
    ((hi.comp_snd μ).mul_bdd (test_kernel_measurable h k l).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ hC z.1 z.2))).symm

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
private theorem kernel_pair (q : G → ℂ) (g y : G) (w : G × G) :
    kernel q q q g w * kernel h k l (y * g) w =
      kernel (fun t ↦ q t * h (y * t)) (fun t ↦ q t * k (y * t))
        (fun t ↦ q t * l (y * t)) g w := by
  simp only [kernel, map_mul, mul_assoc]
  ac_rfl

def moment (μ : Measure G) (q : G → ℂ) (a : C(G, ℂ)) (y : G) : ℂ :=
  ∫ t, q t * a (y * t) ∂μ

omit [μ.IsHaarMeasure] in
private theorem moment_measurable {q : G → ℂ} (hq : Integrable q μ) [IsFiniteMeasure μ] :
    AEStronglyMeasurable (moment μ q h) μ := by
  have hm : Measurable (fun p : G × G ↦ h (p.1 * p.2)) :=
    HasCompactSupport.measurable_of_prod (h.continuous.comp continuous_mul)
      (HasCompactSupport.of_compactSpace _)
  exact (hq.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable).integral_prod_right'

omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
private theorem moment_bound {q : G → ℂ} (hq : Integrable q μ) (y : G) :
    ‖moment μ q h y‖ ≤ (∫ t, ‖q t‖ ∂μ) * ‖h‖ := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hq.norm.mul_const ‖h‖)
  refine Eventually.of_forall fun t ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm _) (norm_nonneg _)

private theorem pairing_rep {q : G → ℂ} (hq : Integrable q μ)
    (hm : Measurable (fun p : G × G ↦ q (p.1 * p.2))) :
    (∫ w, correlation μ q w * (∫ x, kernel h k l x w ∂μ) ∂μ.prod μ) =
      ∫ y, conj (moment μ q h y) * (moment μ q k y * moment μ q l y) ∂μ := by
  let _ := right_invariant μ
  let P (g y : G) := conj (q g * h (y * g)) * (moment μ q k y * moment μ q l y)
  have hi : Integrable (Function.uncurry P) (μ.prod μ) := by
    have mh : Measurable (fun p : G × G ↦ h (p.2 * p.1)) :=
      HasCompactSupport.measurable_of_prod (h.continuous.comp (continuous_snd.mul continuous_fst))
        (HasCompactSupport.of_compactSpace _)
    have hh := (hq.comp_fst μ).mul_bdd mh.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ h.norm_coe_le_norm (p.2 * p.1))
    have hc : Integrable (fun p : G × G ↦ conj (q p.1 * h (p.2 * p.1))) (μ.prod μ) :=
      hh.mono hh.aestronglyMeasurable.star (Eventually.of_forall fun p ↦ by
        simp only [Complex.norm_conj, le_refl])
    exact hc.mul_bdd ((moment_measurable μ k hq).mul
      (moment_measurable μ l hq)).comp_snd (Eventually.of_forall fun p ↦ by
        dsimp only
        rw [norm_mul]
        exact mul_le_mul (moment_bound μ k hq p.2) (moment_bound μ l hq p.2)
          (norm_nonneg _) ((norm_nonneg _).trans (moment_bound μ k hq p.2)))
  rw [kernel_pair_swap μ h k l hq hm]
  calc
    _ = ∫ g, ∫ y, P g y ∂μ ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun g ↦ ?_
      dsimp only
      rw [← integral_mul_right_eq_self (μ := μ)
        (fun x ↦ ∫ w, kernel q q q g w * kernel h k l x w ∂μ.prod μ) g]
      simp only [kernel_pair, kernel_integral, P, moment]
    _ = _ := by
      rw [integral_integral_swap (f := P) hi]
      simp only [P, moment, integral_mul_const, integral_conj]

omit [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [μ.IsHaarMeasure] in
theorem moment_congr {r s : G → ℂ} (e : r =ᵐ[μ] s) : moment μ r h = moment μ s h := by
  funext y
  apply integral_congr_ae
  filter_upwards [e] with t ht using by rw [ht]

theorem pairing {r : G → ℂ} (hr : Integrable r μ) :
    (∫ w, correlation μ r w * (∫ x, kernel h k l x w ∂μ) ∂μ.prod μ) =
      ∫ y, conj (moment μ r h y) * (moment μ r k y * moment μ r l y) ∂μ := by
  obtain ⟨q, hq, hm⟩ := measurable_mul_representative μ hr
  rw [correlation_congr μ hq, moment_congr μ h hq, moment_congr μ k hq, moment_congr μ l hq]
  exact pairing_rep μ h k l (hr.congr hq) hm

theorem moment_triple_eq {r s : G → ℂ} (hr : Integrable r μ) (hs : Integrable s μ)
    (e : correlation μ r =ᵐ[μ.prod μ] correlation μ s) :
    (∫ y, conj (moment μ r h y) * (moment μ r k y * moment μ r l y) ∂μ) =
      ∫ y, conj (moment μ s h y) * (moment μ s k y * moment μ s l y) ∂μ := by
  rw [← pairing μ h k l hr, ← pairing μ h k l hs]
  apply integral_congr_ae
  filter_upwards [e] with w hw using by rw [hw]

theorem moment_gram_eq {r s : G → ℂ} (hr : Integrable r μ) (hs : Integrable s μ)
    (hn : Nonsingular μ r) (e : correlation μ r =ᵐ[μ.prod μ] correlation μ s) :
    (∫ y, conj (moment μ r h y) * moment μ r k y ∂μ) =
      ∫ y, conj (moment μ s h y) * moment μ s k y ∂μ := by
  have hm (q : G → ℂ) (y : G) : moment μ q 1 y = ∫ t, q t ∂μ := by simp [moment]
  have ht := moment_triple_eq μ h k 1 hr hs e
  simp only [hm, ← integral_eq_of_correlation_eq μ hr hs e, ← mul_assoc,
    integral_mul_const] at ht
  exact mul_right_cancel₀ (integral_ne_zero μ hn) ht

end Musiclib.Math.SetTheory.CompactTriple
