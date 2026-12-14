import Math.SetTheory.CompactTriple
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
  (μ : Measure G) [μ.IsHaarMeasure]

private def seqLimit (u : ℕ → ℂ) : ℂ := by
  classical
  exact if h : ∃ z, Tendsto u atTop (𝓝 z) then h.choose else 0

private theorem seqLimit_eq {u : ℕ → ℂ} {z : ℂ} (h : Tendsto u atTop (𝓝 z)) :
    seqLimit u = z := by
  have he : ∃ z, Tendsto u atTop (𝓝 z) := ⟨z, h⟩
  rw [seqLimit, dite_eq_left he]
  exact tendsto_nhds_unique he.choose_spec h

private theorem measurable_seqLimit {X : Type*} [MeasurableSpace X] {u : ℕ → X → ℂ}
    (hu : ∀ n, Measurable (u n)) : Measurable fun x ↦ seqLimit (fun n ↦ u n x) := by
  classical
  let E := {x | ∃ z, Tendsto (fun n ↦ u n x) atTop (𝓝 z)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hu
  refine measurable_of_tendsto_metrizable' atTop (fun n ↦ (hu n).indicator hE) ?_
  apply tendsto_pi_nhds.mpr
  intro x
  by_cases hx : x ∈ E
  · obtain ⟨z, hz⟩ := show ∃ z, Tendsto (fun n ↦ u n x) atTop (𝓝 z) from hx
    simpa only [Set.indicator_of_mem hx, seqLimit_eq hz] using hz
  · have hn : ¬ ∃ z, Tendsto (fun n ↦ u n x) atTop (𝓝 z) := hx
    simp only [Set.indicator_of_notMem hx, seqLimit, dite_eq_right hn]
    exact tendsto_const_nhds

omit [T2Space G] in
theorem continuous_approximation {f : G → ℂ} (hf : Integrable f μ) :
    ∃ u : ℕ → C(G, ℂ), ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have hp := memLp_one_iff_integrable.mpr hf
  choose u hu _ using fun n ↦ hp.exists_boundedContinuous_eLpNorm_sub_le
    ENNReal.one_ne_top (hε n).1.ne'
  have ht : TendstoInMeasure μ (fun n ↦ (u n : G → ℂ)) atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ bot_le) (fun n ↦ ?_)
    rw [eLpNorm_sub_comm]
    exact hu n
  obtain ⟨v, -, hv⟩ := ht.exists_seq_tendsto_ae
  exact ⟨fun n ↦ ⟨u (v n), (u (v n)).continuous⟩, hv⟩

omit [T2Space G] in
theorem measurable_mul_representative {f : G → ℂ} (hf : Integrable f μ) :
    ∃ q : G → ℂ, f =ᵐ[μ] q ∧ Measurable (fun p : G × G ↦ q (p.1 * p.2)) := by
  obtain ⟨u, hv⟩ := continuous_approximation μ hf
  refine ⟨fun x ↦ seqLimit (fun n ↦ u n x), ?_, ?_⟩
  · filter_upwards [hv] with x hx using (seqLimit_eq hx).symm
  · apply measurable_seqLimit (u := fun n (p : G × G) ↦ u n (p.1 * p.2))
    intro n
    exact HasCompactSupport.measurable_of_prod ((u n).continuous.comp continuous_mul)
      (HasCompactSupport.of_compactSpace _)

def kernel (a b c : G → ℂ) (g : G) (w : G × G) : ℂ :=
  conj (a g) * (b (g * w.1) * c (g * w.2))

omit [T2Space G] in
theorem kernel_integrable {a b c : G → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (mb : Measurable (fun p : G × G ↦ b (p.1 * p.2)))
    (mc : Measurable (fun p : G × G ↦ c (p.1 * p.2))) :
    Integrable (Function.uncurry (kernel a b c)) (μ.prod (μ.prod μ)) := by
  have hm : AEStronglyMeasurable (Function.uncurry (kernel a b c)) (μ.prod (μ.prod μ)) := by
    unfold Function.uncurry kernel
    exact ha.aestronglyMeasurable.comp_fst.star.mul ((mb.comp
      (measurable_fst.prodMk measurable_snd.fst)).mul (mc.comp
      (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Eventually.of_forall fun g ↦ ((hb.comp_mul_left g).mul_prod
      (hc.comp_mul_left g)).const_mul (conj (a g))
  · simp only [Function.uncurry_apply_pair, kernel, norm_mul, Complex.norm_conj,
      integral_const_mul]
    apply (ha.norm.mul_const ((∫ u, ‖b u‖ ∂μ) * ∫ v, ‖c v‖ ∂μ)).congr
    refine Eventually.of_forall fun g ↦ ?_
    dsimp only
    rw [integral_prod_mul (fun u ↦ ‖b (g * u)‖) (fun v ↦ ‖c (g * v)‖),
      integral_mul_left_eq_self (fun u ↦ ‖b u‖), integral_mul_left_eq_self (fun v ↦ ‖c v‖)]

omit [T2Space G] in
theorem kernel_integral (a b c : G → ℂ) (g : G) :
    (∫ w, kernel a b c g w ∂μ.prod μ) =
      conj (a g) * ((∫ t, b t ∂μ) * ∫ t, c t ∂μ) := by
  unfold kernel
  rw [integral_const_mul, integral_prod_mul (fun u ↦ b (g * u)) (fun v ↦ c (g * v)),
    integral_mul_left_eq_self, integral_mul_left_eq_self]

omit [T2Space G] in
theorem correlation_integrals {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (correlation μ f) (μ.prod μ) ∧
    (∫ w, correlation μ f w ∂μ.prod μ) =
      conj (∫ t, f t ∂μ) * ((∫ t, f t ∂μ) * ∫ t, f t ∂μ) := by
  obtain ⟨q, hq, hm⟩ := measurable_mul_representative μ hf
  have hi := hf.congr hq
  have hk := kernel_integrable μ hi hi hi hm hm
  have he : correlation μ f = fun w ↦ ∫ g, kernel q q q g w ∂μ := by
    rw [correlation_congr μ hq]
    funext w
    simp only [correlation, kernel, mul_assoc]
  rw [he, integral_congr_ae hq]
  refine ⟨hk.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := kernel q q q) hk]
  simp only [kernel_integral, integral_mul_const, integral_conj]

private theorem cubic_injective : Function.Injective (fun z : ℂ ↦ conj z * (z * z)) := by
  intro z w h
  have he := congrArg norm h
  simp only [norm_mul, Complex.norm_conj] at he
  have hn : ‖z‖ = ‖w‖ := by
    apply (pow_left_strictMonoOn₀ (n := 3) (by decide)).injOn
      (norm_nonneg z) (norm_nonneg w)
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using he
  by_cases hw : w = 0
  · subst w
    exact norm_eq_zero.mp (hn.trans norm_zero)
  have hz : conj z * z = conj w * w := by
    rw [mul_comm, Complex.mul_conj, mul_comm (conj w), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  simp only [← mul_assoc, hz] at h
  have hwc : conj w ≠ 0 := by simpa using hw
  exact mul_left_cancel₀ (mul_ne_zero hwc hw) h

omit [T2Space G] in
theorem integral_eq_of_correlation_eq {r s : G → ℂ} (hr : Integrable r μ)
    (hs : Integrable s μ) (h : correlation μ r =ᵐ[μ.prod μ] correlation μ s) :
    (∫ t, r t ∂μ) = ∫ t, s t ∂μ := by
  apply cubic_injective
  exact (correlation_integrals μ hr).2.symm.trans
    ((integral_congr_ae h).trans (correlation_integrals μ hs).2)

omit [T2Space G] in
theorem right_invariant : μ.IsMulRightInvariant := by
  constructor
  intro t
  let ν := μ.map (fun g ↦ g * t)
  have he := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hu : ν Set.univ = μ Set.univ := by
    rw [show ν = _ from rfl, Measure.map_apply (measurable_mul_const t) MeasurableSet.univ]
    rfl
  rw [he, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hu
  have hc : Measure.haarScalarFactor ν μ = 1 := by
    apply ENNReal.coe_injective
    rw [ENNReal.coe_one]
    exact (ENNReal.mul_left_inj (NeZero.ne _) (measure_ne_top μ _)).mp
      (hu.trans (one_mul _).symm)
  exact he.trans (by rw [hc, one_smul])

end Musiclib.Math.SetTheory.CompactTriple
