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
  rw [seqLimit, dif_pos he]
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
  · simp only [Set.indicator_of_notMem hx, seqLimit, dif_neg hx]
    exact tendsto_const_nhds

theorem measurable_mul_representative {f : G → ℂ} (hf : Integrable f μ) :
    ∃ q : G → ℂ, f =ᵐ[μ] q ∧ Measurable (fun p : G × G ↦ q (p.1 * p.2)) := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose u hu _ using fun n ↦ (memLp_one_iff_integrable.mpr hf)
    .exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top (hε n).ne'
  have ht : TendstoInMeasure μ (fun n ↦ (u n : G → ℂ)) atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ bot_le) (fun n ↦ ?_)
    rw [eLpNorm_sub_comm]
    exact hu n
  obtain ⟨v, -, hv⟩ := ht.exists_seq_tendsto_ae
  refine ⟨fun x ↦ seqLimit (fun n ↦ u (v n) x), ?_, ?_⟩
  · filter_upwards [hv] with x hx using (seqLimit_eq hx).symm
  · apply measurable_seqLimit (u := fun n (p : G × G) ↦ u (v n) (p.1 * p.2))
    intro n
    exact HasCompactSupport.measurable_of_prod ((u (v n)).continuous.comp continuous_mul)
      (HasCompactSupport.of_compactSpace _)

def kernel (a b c : G → ℂ) (g : G) (w : G × G) : ℂ :=
  conj (a g) * (b (g * w.1) * c (g * w.2))

omit [T2Space G] in
theorem kernel_integrable {a b c : G → ℂ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (mb : Measurable (fun p : G × G ↦ b (p.1 * p.2)))
    (mc : Measurable (fun p : G × G ↦ c (p.1 * p.2))) :
    Integrable (Function.uncurry (kernel a b c)) (μ.prod (μ.prod μ)) := by
  have hm : AEStronglyMeasurable (Function.uncurry (kernel a b c)) (μ.prod (μ.prod μ)) := by
    exact ha.aestronglyMeasurable.fst.star.mul ((mb.comp
      (measurable_fst.prodMk measurable_snd.fst)).mul (mc.comp
      (measurable_fst.prodMk measurable_snd.snd))).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Eventually.of_forall fun g ↦ ((hb.comp_mul_left g).mul_prod
      (hc.comp_mul_left g)).const_mul _
  · simp only [Function.uncurry_apply_pair, kernel, norm_mul, Complex.norm_conj,
      integral_const_mul, integral_prod_mul, integral_mul_left_eq_self]
    exact ha.norm.mul_const _

omit [CompactSpace G] [T2Space G] in
theorem kernel_integral (a b c : G → ℂ) (g : G) :
    (∫ w, kernel a b c g w ∂μ.prod μ) =
      conj (a g) * ((∫ t, b t ∂μ) * ∫ t, c t ∂μ) := by
  unfold kernel
  rw [integral_const_mul, integral_prod_mul (fun u ↦ b (g * u)) (fun v ↦ c (g * v)),
    integral_mul_left_eq_self, integral_mul_left_eq_self]

end Musiclib.Math.SetTheory.CompactTriple
