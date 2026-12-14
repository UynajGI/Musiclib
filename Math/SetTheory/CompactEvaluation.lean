import Math.SetTheory.CompactTransport

noncomputable section
namespace Musiclib.Math.SetTheory.CompactTriple
open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def point (x : G) : tests G →ₐ[ℂ] ℂ where
  toFun a := a.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

omit [BorelSpace G] [μ.IsHaarMeasure] in
private theorem gram_pow (a : tests G) (n : ℕ) :
    gram μ (a ^ n) (a ^ n) = ↑(∫ t, (‖a.val t‖ ^ 2) ^ n ∂μ) := by
  rw [gram, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  change conj (point t (a ^ n)) * point t (a ^ n) = _
  rw [map_pow, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, pow_right_comm]
  rfl

variable {r s : G → ℂ} (hr : Integrable r μ) (hs : Integrable s μ) (hn : Nonsingular μ r)
  (e : correlation μ r =ᵐ[μ.prod μ] correlation μ s)

private theorem transport_bound (a : tests G) (ha : ∀ t, ‖a.val t‖ < 1) :
    ‖(transport μ hr hs hn e a).val 1‖ ≤ 1 := by
  let T := transport μ hr hs hn e
  have hp (n : ℕ) : T (a ^ n) = T a ^ n := by
    induction n with
    | zero => simpa only [pow_zero] using transport_one μ hr hs hn e
    | succ n ih => rw [pow_succ, transport_mul, ih, pow_succ]
  have eq (n : ℕ) : (∫ t, (‖(T a).val t‖ ^ 2) ^ n ∂μ) = ∫ t, (‖a.val t‖ ^ 2) ^ n ∂μ := by
    apply Complex.ofReal_injective
    rw [← gram_pow, ← gram_pow, ← hp, transport_gram]
  have hlt (t : G) : ‖a.val t‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (ha t) (by decide)
  have lim : Tendsto (fun n : ℕ ↦ ∫ t, (‖a.val t‖ ^ 2) ^ n ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
      (F := fun (n : ℕ) t ↦ (‖a.val t‖ ^ 2) ^ n) (f := fun _ ↦ 0)
      (fun n ↦ ((a.val.continuous.norm.pow 2).pow n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
        exact pow_le_one₀ (sq_nonneg _) (hlt t).le)
      (Eventually.of_forall fun t ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (hlt t))
    simpa only [integral_zero] using h
  let f (t : G) := max (‖(T a).val t‖ ^ 2 - 1) 0
  have hc : Continuous f := (((T a).val.continuous.norm.pow 2).sub continuous_const).max
    continuous_const
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hle : (∫ t, f t ∂μ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [eventually_gt_atTop 0] with n hn0
    rw [← eq]
    have hc' := ((T a).val.continuous.norm.pow 2).pow n
    apply integral_mono hi
      (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro t
    have hz := pow_nonneg (sq_nonneg ‖(T a).val t‖) n
    refine max_le ?_ hz
    rcases le_total (‖(T a).val t‖ ^ 2) 1 with h | h
    · exact (sub_nonpos.mpr h).trans hz
    exact (sub_le_self _ zero_le_one).trans (le_self_pow₀ h hn0.ne')
  by_contra! h
  have hpos : 0 < f 1 := lt_max_of_lt_left (sub_pos.mpr (one_lt_pow₀ h (by decide)))
  exact hle.not_gt (integral_pos_of_integrable_nonneg_nonzero hc hi (fun _ ↦ le_max_right _ _)
    hpos.ne')

omit [MeasurableSpace G] [BorelSpace G] in
private theorem point_of_bound (φ : tests G →ₐ[ℂ] ℂ)
    (hb : ∀ a : tests G, (∀ t, ‖a.val t‖ < 1) → ‖φ a‖ ≤ 1) :
    ∃ x : G, ∀ a, φ a = point x a := by
  classical
  by_contra! hn
  let d (a : tests G) := a - φ a • (1 : tests G)
  have hd (a) : φ (d a) = 0 := by simp [d]
  let U (a : tests G) := {x : G | (d a).val x ≠ 0}
  have cover : Set.univ ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨a, ha⟩ := hn x
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    change point x (d a) ≠ 0
    simpa [d, sub_eq_zero] using ha.symm
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U
    (fun a ↦ isOpen_ne_fun (d a).val.continuous continuous_const) cover
  let q := ∑ a ∈ S, d a * star (d a)
  have hq : φ q = 0 := by simp [q, hd]
  have hval (t : G) : point t q = ↑(∑ a ∈ S, ‖(d a).val t‖ ^ 2 : ℝ) := by
    unfold q
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul]
    change (d a).val t * conj ((d a).val t) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpos (t : G) : 0 < ∑ a ∈ S, ‖(d a).val t‖ ^ 2 := by
    obtain ⟨a, ha, ht⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ t))
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨a, ha, pow_pos (norm_pos_iff.mpr ht) 2⟩
  have hreal (t : G) : point t q = ↑‖q.val t‖ := by
    change point t q = ↑‖point t q‖
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos t)]
  have hp (t : G) : 0 < ‖q.val t‖ := by
    change 0 < ‖point t q‖
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos t)]
    exact hpos t
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    q.val.continuous.norm.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    q.val.continuous.norm.continuousOn
  let M := ‖q.val x‖
  obtain ⟨c, hc, hM⟩ := exists_between (sub_lt_self M (hp y))
  have hc0 : 0 < c := lt_of_le_of_lt (sub_nonneg.mpr (hx (Set.mem_univ y))) hc
  let b := (M : ℂ) • (1 : tests G) - q
  have small (t : G) : ‖point t b‖ < c := by
    simp only [b, map_sub, map_smul, map_one, smul_eq_mul, mul_one, hreal]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hx (Set.mem_univ t)))]
    exact lt_of_le_of_lt (sub_le_sub_left (hy (Set.mem_univ t)) M) hc
  have hc' : ‖(c : ℂ)⁻¹‖ = c⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have bound := hb ((c : ℂ)⁻¹ • b) (fun t ↦ by
    change ‖point t ((c : ℂ)⁻¹ • b)‖ < 1
    rw [map_smul, norm_smul, hc', inv_mul_lt_iff₀ hc0, mul_one]
    exact small t)
  have hb' : φ b = ↑M := by
    unfold b
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one, hq, sub_zero]
  rw [map_smul, norm_smul, hc', hb', Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hp x), inv_mul_le_iff₀ hc0, mul_one] at bound
  exact hM.not_ge bound

theorem transport_point :
    ∃ x : G, ∀ a : tests G, (transport μ hr hs hn e a).val 1 = a.val x := by
  let T := transport μ hr hs hn e
  let φ : tests G →ₐ[ℂ] ℂ :=
    { toFun := fun a ↦ point 1 (T a)
      map_zero' := by rw [map_zero, map_zero]
      map_one' := by rw [transport_one, map_one]
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_mul' := fun a b ↦ by rw [transport_mul, map_mul]
      commutes' := fun z ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul, transport_one,
        map_smul, map_one, smul_eq_mul, mul_one]; rfl }
  exact point_of_bound φ (transport_bound μ hr hs hn e)

theorem reconstruction [T2Space G] : Reconstruction μ := by
  intro r s hr hs hn e
  obtain ⟨x, hx⟩ := transport_point μ hr hs hn e
  apply translate_of_moment_point μ hr hs (tests G) (tests_separate μ) x
  intro h hh
  have ht := hx (onTests μ hr ⟨h, hh⟩)
  rw [transport_apply, onTests_apply, onTests_apply] at ht
  exact ht

theorem correlation_eq_iff_translate [T2Space G] (hr : Integrable r μ) (hs : Integrable s μ)
    (hn : Nonsingular μ r) : correlation μ r =ᵐ[μ.prod μ] correlation μ s ↔ Translate μ r s :=
  ⟨reconstruction μ r s hr hs hn, translate_preserves μ⟩

end Musiclib.Math.SetTheory.CompactTriple
