import Math.Expectation.Xenakis
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

noncomputable section
namespace Musiclib.Expectation.Xenakis
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem Clock.adjacent_indep (u : Clock P) (a s t : ℝ≥0) :
    IndepFun (u.arrivals a s) (u.arrivals (a + s) t) P := by
  have disjoint : ∀ i j : Fin 2, i ≠ j →
      ![a, a + s] i + ![s, t] i ≤ ![a, a + s] j ∨
      ![a, a + s] j + ![s, t] j ≤ ![a, a + s] i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact (u.independent ![a, a + s] ![s, t] disjoint).indepFun (show (0 : Fin 2) ≠ 1 by decide)

theorem Clock.split_probability (u : Clock P) (a s t : ℝ≥0) (i j : ℕ) :
    P.real {ω | u.arrivals a (s + t) ω = i + j ∧ u.arrivals a s ω = i} =
      mass (u.rate * (s : ℝ)) i * mass (u.rate * (t : ℝ)) j := by
  have events : {ω | u.arrivals a (s + t) ω = i + j ∧ u.arrivals a s ω = i} =
      {ω | u.arrivals a s ω = i} ∩ {ω | u.arrivals (a + s) t ω = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, u.additive]
    omega
  have h := (u.adjacent_indep a s t).measure_inter_preimage_eq_mul {i} {j}
    (measurableSet_singleton i) (measurableSet_singleton j)
  rw [events, ← show P.real {ω | u.arrivals a s ω = i} = mass (u.rate * (s : ℝ)) i from
    u.count_probability a s i, ← show P.real {ω | u.arrivals (a + s) t ω = j} =
    mass (u.rate * (t : ℝ)) j from u.count_probability (a + s) t j]
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hr
  unfold Measure.real
  exact hr

theorem split_mass (rate s t : ℝ) (ht : 0 < s + t) (i j : ℕ) :
    mass (rate * s) i * mass (rate * t) j = mass (rate * (s + t)) (i + j) *
      ((Nat.choose (i + j) j : ℝ) * (s / (s + t)) ^ i * (t / (s + t)) ^ j) := by
  have fact : (Nat.choose (i + j) j : ℝ) * i.factorial * j.factorial = (i + j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have cf : (Nat.choose (i + j) j : ℝ) ≠ 0 := by
    have h : 0 < Nat.choose (i + j) j := Nat.choose_pos (Nat.le_add_left _ _)
    positivity
  have ex : Real.exp (-(rate * (s + t))) = Real.exp (-(rate * s)) * Real.exp (-(rate * t)) := by
    rw [mul_add, neg_add, Real.exp_add]
  unfold mass
  rw [ex, pow_add, ← fact]
  simp only [div_pow, mul_pow]
  field_simp

theorem Clock.conditional_split (u : Clock P) (a s t : ℝ≥0) (ht : 0 < (s : ℝ) + t) (i j : ℕ) :
    P.real {ω | u.arrivals a (s + t) ω = i + j ∧ u.arrivals a s ω = i} =
      P.real {ω | u.arrivals a (s + t) ω = i + j} *
        ((Nat.choose (i + j) j : ℝ) * ((s : ℝ) / (s + (t : ℝ))) ^ i *
          ((t : ℝ) / (s + (t : ℝ))) ^ j) := by
  rw [u.split_probability, u.count_probability, NNReal.coe_add]
  exact split_mass _ _ _ ht i j

def ageLaw (T : ℝ) : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ioc 0 T)

theorem ageLaw_product {T : ℝ} (hT : 0 < T) (D : Measure ℝ) [IsProbabilityMeasure D]
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    ((ageLaw T).prod D).real s = (∫ x in (0 : ℝ)..T, D.real {d | (x, d) ∈ s}) / T := by
  have hm : Measurable (fun x : ℝ ↦ D (Set.preimage (Prod.mk x) s)) :=
    measurable_measure_prodMk_left hs
  have e := integral_toReal (μ := ageLaw T) hm.aemeasurable
    (Filter.Eventually.of_forall (fun x ↦ measure_lt_top D _))
  rw [measureReal_def, Measure.prod_apply hs, ← e]
  simp only [ageLaw, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le,
    smul_eq_mul, intervalIntegral.integral_of_le hT.le, div_eq_inv_mul, measureReal_def]
  <;> rfl

structure Unordered (Q : Measure Ω) (T : ℝ) (D : Measure ℝ) (n : ℕ) where
  age : Fin n → Ω → ℝ
  duration : Fin n → Ω → ℝ
  window : ∀ i ω, age i ω ∈ Set.Ioc 0 T
  positive : ∀ i ω, 0 < duration i ω
  ages : ∀ i, HasLaw (age i) (ageLaw T) Q
  lengths : ∀ i, HasLaw (duration i) D Q
  independent : iIndepFun (Sum.elim age duration : Fin n ⊕ Fin n → Ω → ℝ) Q

namespace Unordered
variable {T : ℝ} {D : Measure ℝ} {n : ℕ} (x : Unordered P T D n)

def mark (i : Fin n) (ω : Ω) := (x.age i ω, x.duration i ω)

def onset (i : Fin n) (ω : Ω) := T - x.age i ω

def alive (i : Fin n) : Set Ω := {ω | x.age i ω < x.duration i ω}

theorem event (i : Fin n) :
    x.alive i = {ω | x.onset i ω ≤ T ∧ T < x.onset i ω + x.duration i ω} := by
  ext ω
  have ha := (x.window i ω).1
  simp only [alive, onset, Set.mem_ofPred_eq]
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    linarith [h.2]

theorem mark_law (i : Fin n) : HasLaw (x.mark i) ((ageLaw T).prod D) P := by
  letI := x.independent.isProbabilityMeasure
  have h : IndepFun (x.age i) (x.duration i) P :=
    x.independent.indepFun (show (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr i by simp)
  exact h.hasLaw_prod (x.ages i) (x.lengths i)

theorem marks_indep (i j : Fin n) (hij : i ≠ j) : IndepFun (x.mark i) (x.mark j) P := by
  have hm : ∀ k : Fin n ⊕ Fin n, AEMeasurable (Sum.elim x.age x.duration k) P := by
    rintro (k | k)
    · exact (x.ages k).aemeasurable
    · exact (x.lengths k).aemeasurable
  exact x.independent.indepFun_prodMk_prodMk₀ hm (.inl i) (.inr i) (.inl j) (.inr j)
    (by simp [hij]) (by simp) (by simp) (by simp [hij])

theorem survival_law [IsProbabilityMeasure D] (hT : 0 < T) :
    let p := survival (fun u ↦ D.real (Set.Ioi u)) T
    (∀ i, P.real (x.alive i) = p) ∧
    ∀ i j, i ≠ j → P.real (x.alive i ∩ x.alive j) = p^2 := by
  refine uniform_marks (P := P) T D x.mark ?_ ?_
  · intro i s hs
    have h := (x.mark_law i).measureReal_eq (p := fun z ↦ z ∈ s) hs
    exact h.trans (ageLaw_product hT D s hs)
  · intro i j hij s u hs hu
    have h := (x.marks_indep i j hij).measure_inter_preimage_eq_mul s u hs hu
    simp only [measureReal_def, h, ENNReal.toReal_mul]

theorem sums [IsProbabilityMeasure D] (hT : 0 < T) :
    let p := survival (fun u ↦ D.real (Set.Ioi u)) T
    (∑ i, P.real (x.alive i)) = n * p ∧
    (∑ i, ∑ j ∈ Finset.univ.erase i, P.real (x.alive i ∩ x.alive j)) / 2 =
      n * ((n : ℝ) - 1) / 2 * p^2 := by
  obtain ⟨single, pair⟩ := x.survival_law hT
  refine conditional_counts (P := P) (survival (fun u ↦ D.real (Set.Ioi u)) T)
    x.onset x.duration T x.positive x.alive x.event ?_ ?_
  · intro i
    rw [← single i, x.event]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, x.positive, true_and, sub_lt_iff_lt_add, add_comm]
  · intro i j hij
    rw [pair i j hij, single, single, pow_two]

def voices (ω : Ω) : ℝ := ∑ i, (x.alive i).indicator 1 ω

def dyads (ω : Ω) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, (x.alive i ∩ x.alive j).indicator 1 ω) / 2

theorem alive_measurable (i : Fin n) : NullMeasurableSet (x.alive i) P :=
  (x.mark_law i).aemeasurable.nullMeasurableSet_preimage
    (show MeasurableSet activeRegion from measurableSet_lt measurable_fst measurable_snd)

private theorem indicator_mean {s : Set Ω} (hs : NullMeasurableSet s P) :
    (∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) = P.real s := by
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]

theorem means [IsProbabilityMeasure D] (hT : 0 < T) :
    let p := survival (fun u ↦ D.real (Set.Ioi u)) T
    (∫ ω, x.voices ω ∂P) = n * p ∧
    (∫ ω, x.dyads ω ∂P) = n * ((n : ℝ) - 1) / 2 * p^2 := by
  letI := x.independent.isProbabilityMeasure
  have h₁ (i : Fin n) : Integrable ((x.alive i).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ (x.alive_measurable i)
  have hm (i j : Fin n) := (x.alive_measurable i).inter (x.alive_measurable j)
  have h₂ (i j : Fin n) : Integrable ((x.alive i ∩ x.alive j).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ (hm i j)
  obtain ⟨first, second⟩ := x.sums hT
  constructor
  · unfold voices
    rw [integral_finsetSum _ (fun i _ ↦ h₁ i), ← first]
    exact Finset.sum_congr rfl (fun i _ ↦ indicator_mean (x.alive_measurable i))
  · unfold dyads
    rw [integral_div, integral_finsetSum _ (fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) (fun j _ ↦ h₂ i j)), ← second]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ ↦ h₂ i j)]
    exact Finset.sum_congr rfl (fun j _ ↦ indicator_mean (hm i j))

end Unordered

theorem Clock.marked_means {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (u : Clock P)
    (a t : ℝ≥0) (ht : 0 < (t : ℝ)) (D : Measure ℝ) [IsProbabilityMeasure D]
    (Q : ∀ n, Measure (Ξ n)) (x : ∀ n, Unordered (Q n) t D n) :
    let m := (u.rate : ℝ) * ∫ y in (0 : ℝ)..t, D.real (Set.Ioi y)
    HasSum (fun n ↦ P.real {ω | u.arrivals a t ω = n} * ∫ z, (x n).voices z ∂Q n) m ∧
    HasSum (fun n ↦ P.real {ω | u.arrivals a t ω = n} * ∫ z, (x n).dyads z ∂Q n) (m^2 / 2) := by
  simp_rw [u.count_probability, fun n ↦ ((x n).means ht).1, fun n ↦ ((x n).means ht).2]
  exact marked_pairs u.rate t ht (fun y ↦ D.real (Set.Ioi y))

namespace Clock

variable (u : Clock P)

private theorem poisson_integral (a t : ℝ≥0) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (m : ℝ)
    (hs : HasSum (fun n ↦ mass (u.rate * (t : ℝ)) n * f n) m) :
    Integrable (fun ω ↦ f (u.arrivals a t ω)) P ∧ (∫ ω, f (u.arrivals a t ω) ∂P) = m := by
  have hi : Integrable f (poissonMeasure (u.rate * t)) := by
    rw [integrable_poissonMeasure_iff]
    simp only [Real.norm_eq_abs, fun n ↦ abs_of_nonneg (hf n), NNReal.coe_mul]
    exact hs.summable
  refine ⟨(u.stationary a t).integrable_comp hi, ?_⟩
  have h := (u.stationary a t).integral_comp (f := f) hi.aestronglyMeasurable
  rw [countLaw, integral_poissonMeasure] at h
  simp only [smul_eq_mul, NNReal.coe_mul, Function.comp_apply] at h
  exact h.trans hs.tsum_eq

def total (a t : ℝ≥0) (ω : Ω) : ℝ := u.arrivals a t ω

theorem first_moment (a t : ℝ≥0) :
    Integrable (u.total a t) P ∧ (∫ ω, u.total a t ω ∂P) = (u.rate : ℝ) * t :=
  u.poisson_integral a t (fun n ↦ n) (fun _ ↦ Nat.cast_nonneg _) _ (attacks _)

theorem second_moment (a t : ℝ≥0) :
    Integrable (fun ω ↦ u.total a t ω * (u.total a t ω - 1)) P ∧
    (∫ ω, u.total a t ω * (u.total a t ω - 1) ∂P) = ((u.rate : ℝ) * t)^2 := by
  have h := (sounding ((u.rate : ℝ) * t) 1).2.mul_right 2
  refine u.poisson_integral a t (fun n ↦ (n : ℝ) * (n - (1 : ℝ))) ?_ _ ?_
  · rintro (_ | n)
    · simp
    · simp only [Nat.cast_succ, add_sub_cancel_right]
      positivity
  · convert h using 1
    · funext n
      ring
    · ring

theorem nested (a s t : ℝ≥0) :
    (∫ ω, u.total a (s + t) ω * u.total (a + s) t ω - u.total (a + s) t ω ∂P) =
      ((u.rate : ℝ) * (s + (t : ℝ))) * (u.rate * (t : ℝ)) := by
  have h : IndepFun (u.total a s) (u.total (a + s) t) P :=
    (u.adjacent_indep a s t).comp (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))
      (measurable_of_countable (fun n : ℕ ↦ (n : ℝ)))
  obtain ⟨hs, es⟩ := u.first_moment a s
  obtain ⟨ht, et⟩ := u.first_moment (a + s) t
  obtain ⟨hp, ep⟩ := u.second_moment (a + s) t
  have cross := h.integral_mul_eq_mul_integral hs.aestronglyMeasurable ht.aestronglyMeasurable
  have e (ω : Ω) : u.total a (s + t) ω * u.total (a + s) t ω - u.total (a + s) t ω =
      (u.total a s * u.total (a + s) t) ω + u.total (a + s) t ω * (u.total (a + s) t ω - 1) := by
    simp only [total, u.additive, Nat.cast_add, Pi.mul_apply]
    ring
  simp_rw [e]
  rw [integral_add (h.integrable_mul hs ht) hp, cross, es, et, ep]
  ring

def recent (a T s : ℝ≥0) : Ω → ℝ := u.total (a + (T - s)) s

def distinct (a T s t : ℝ≥0) (ω : Ω) : ℝ :=
  u.recent a T s ω * u.recent a T t ω - u.recent a T (min s t) ω

private theorem suffix_start (a : ℝ≥0) {T s t : ℝ≥0} (ht : t ≤ s) (hs : s ≤ T) :
    a + (T - s) + (s - t) = a + (T - t) := by
  have e : a + (T - s) + (s - t) + t = a + (T - t) + t := by
    rw [add_assoc, tsub_add_cancel_of_le ht, add_assoc, tsub_add_cancel_of_le hs,
      add_assoc, tsub_add_cancel_of_le (ht.trans hs)]
  exact add_right_cancel e

private theorem distinct_of_le (a T s t : ℝ≥0) (ht : t ≤ s) (hs : s ≤ T) :
    (∫ ω, u.distinct a T s t ω ∂P) = ((u.rate : ℝ) * s) * (u.rate * (t : ℝ)) := by
  have len : ((s - t : ℝ≥0) : ℝ) + t = s := by
    rw [← NNReal.coe_add, tsub_add_cancel_of_le ht]
  have e := u.nested (a + (T - s)) (s - t) t
  rw [suffix_start a ht hs, tsub_add_cancel_of_le ht, len] at e
  simpa only [distinct, recent, min_eq_right ht] using e

theorem distinct_mean (a T s t : ℝ≥0) (hs : s ≤ T) (ht : t ≤ T) :
    (∫ ω, u.distinct a T s t ω ∂P) = ((u.rate : ℝ) * s) * (u.rate * (t : ℝ)) := by
  rcases le_total t s with h | h
  · exact u.distinct_of_le a T s t h hs
  · have e : u.distinct a T s t = u.distinct a T t s := by
      funext ω
      unfold distinct
      rw [mul_comm, min_comm]
    rw [e, u.distinct_of_le a T t s h ht, mul_comm]

def span (T : ℝ≥0) (d : ℝ) : ℝ≥0 := ⟨max (min (T : ℝ) d) 0, le_max_right _ _⟩

theorem span_le (T : ℝ≥0) (d : ℝ) : span T d ≤ T :=
  max_le (min_le_left _ _) T.property

theorem span_event (T : ℝ≥0) (d y : ℝ) (hy : 0 ≤ y) (hyT : y < T) :
    y < span T d ↔ y < d := by
  change y < max (min (T : ℝ) d) 0 ↔ _
  simp only [lt_max_iff, lt_min_iff, hyT, true_and, not_lt.mpr hy, or_false]

private theorem span_volume (T : ℝ≥0) (d : ℝ) :
    (volume.restrict (Set.Ioc 0 (T : ℝ))).real (Set.Iio d) = span T d := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iio]
  change volume.real (Set.Iio d ∩ Set.Ioc 0 (T : ℝ)) = max (min (T : ℝ) d) 0
  rcases le_or_gt d (T : ℝ) with h | h
  · have e : Set.Iio d ∩ Set.Ioc 0 (T : ℝ) = Set.Ioo 0 d := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, hx.2.le.trans h⟩⟩
    rw [e, Real.volume_real_Ioo, sub_zero, min_eq_right h]
  · have e : Set.Iio d ∩ Set.Ioc 0 (T : ℝ) = Set.Ioc 0 (T : ℝ) := by
      ext x
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx.2.trans_lt h, hx⟩⟩
    rw [e, Real.volume_real_Ioc, sub_zero, min_eq_left h.le]

theorem span_integral (T : ℝ≥0) (D : Measure ℝ) [IsProbabilityMeasure D] :
    (∫ d, (span T d : ℝ) ∂D) = ∫ y in (0 : ℝ)..T, D.real (Set.Ioi y) := by
  let V : Measure ℝ := volume.restrict (Set.Ioc 0 (T : ℝ))
  letI : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hr : MeasurableSet activeRegion := measurableSet_lt measurable_fst measurable_snd
  have hd : Measurable (fun d : ℝ ↦ V (Set.Iio d)) := measurable_measure_prodMk_right hr
  have hy : Measurable (fun y : ℝ ↦ D (Set.Ioi y)) := measurable_measure_prodMk_left hr
  have h := integral_toReal (μ := D) hd.aemeasurable
    (Filter.Eventually.of_forall (fun d ↦ measure_lt_top V _))
  have k := integral_toReal (μ := V) hy.aemeasurable
    (Filter.Eventually.of_forall (fun y ↦ measure_lt_top D _))
  calc
    _ = ∫ d, V.real (Set.Iio d) ∂D := by simp only [V, span_volume]
    _ = (V.prod D).real activeRegion := by rw [measureReal_def, Measure.prod_apply_symm hr]; exact h
    _ = ∫ y, D.real (Set.Ioi y) ∂V := by rw [measureReal_def, Measure.prod_apply hr]; exact k.symm
    _ = ∫ y in (0 : ℝ)..(T : ℝ), D.real (Set.Ioi y) :=
      (intervalIntegral.integral_of_le (f := fun y ↦ D.real (Set.Ioi y))
        (μ := volume) (show (0 : ℝ) ≤ (T : ℝ) from T.property)).symm

theorem independent_lengths (a T : ℝ≥0) (D : Measure ℝ) [IsProbabilityMeasure D] :
    let m := (u.rate : ℝ) * ∫ y in (0 : ℝ)..T, D.real (Set.Ioi y)
    (∫ d, ∫ ω, u.recent a T (span T d) ω ∂P ∂D) = m ∧
    (∫ z : ℝ × ℝ, ∫ ω, u.distinct a T (span T z.1) (span T z.2) ω ∂P ∂D.prod D) / 2 =
      m^2 / 2 := by
  let f := fun d : ℝ ↦ (u.rate : ℝ) * (span T d : ℝ)
  have h (d : ℝ) : (∫ ω, u.recent a T (span T d) ω ∂P) = f d :=
    (u.first_moment _ _).2
  have e (z : ℝ × ℝ) : (∫ ω, u.distinct a T (span T z.1) (span T z.2) ω ∂P) =
      f z.1 * f z.2 := u.distinct_mean a T _ _ (span_le _ _) (span_le _ _)
  have k : (∫ d, f d ∂D) = (u.rate : ℝ) * ∫ y in (0 : ℝ)..T, D.real (Set.Ioi y) := by
    unfold f
    rw [integral_const_mul, span_integral]
  constructor
  · simp_rw [h]
    exact k
  · simp_rw [e]
    rw [integral_prod_mul f f, k, pow_two]

end Clock

def hit (y d : ℝ) : ℝ := (Set.Ioi y).indicator 1 d

theorem hit_eq (y d : ℝ) : hit y d = if y < d then 1 else 0 := by
  simp [hit, Set.indicator, Set.mem_Ioi]

theorem hit_min (y d e : ℝ) : hit y d * hit y e = hit y (min d e) := by
  by_cases hd : y < d <;> by_cases he : y < e <;> simp [hit_eq, lt_min_iff, hd, he]

structure Enumeration (u : Clock P) (a T : ℝ≥0) where
  size : Ω → ℕ
  age : ℕ → Ω → ℝ
  measurable_size : Measurable size
  measurable_age : ∀ i, Measurable (age i)
  window : ∀ ω i, i < size ω → age i ω ∈ Set.Ico 0 (T : ℝ)
  counts : ∀ s : ℝ≥0, s ≤ T → ∀ᵐ ω ∂P,
    ∑ i ∈ Finset.range (size ω), hit (age i ω) s = u.recent a T s ω

namespace Enumeration

variable {u : Clock P} {a T : ℝ≥0} (x : Enumeration u a T)

def one (ω : Ω) (d : ℝ) := ∑ i ∈ Finset.range (x.size ω), hit (x.age i ω) d

def two (ω : Ω) (z : ℝ × ℝ) :=
  ∑ i ∈ Finset.range (x.size ω), ∑ j ∈ (Finset.range (x.size ω)).erase i,
    hit (x.age i ω) z.1 * hit (x.age j ω) z.2

theorem size_eq : ∀ᵐ ω ∂P, (x.size ω : ℝ) = u.total a T ω := by
  filter_upwards [x.counts T le_rfl] with ω h
  have e : (∑ i ∈ Finset.range (x.size ω), hit (x.age i ω) T) =
      ∑ _i ∈ Finset.range (x.size ω), (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (hit_eq _ _).trans (if_pos (x.window ω i (Finset.mem_range.mp hi)).2)
  rw [e] at h
  simpa [Clock.recent] using h

theorem two_eq (ω : Ω) (z : ℝ × ℝ) : x.two ω z =
    x.one ω z.1 * x.one ω z.2 - x.one ω (min z.1 z.2) := by
  rw [eq_sub_iff_add_eq]
  unfold one two
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hit_min, ← Finset.mul_sum, ← mul_add, Finset.sum_erase_add _ _ hi]

theorem one_eq (d : ℝ) : ∀ᵐ ω ∂P, x.one ω d = u.recent a T (Clock.span T d) ω := by
  filter_upwards [x.counts _ (Clock.span_le T d)] with ω h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hy, ht⟩ := x.window ω i (Finset.mem_range.mp hi)
  simp only [hit_eq, Clock.span_event T d _ hy ht]

theorem two_count (z : ℝ × ℝ) : ∀ᵐ ω ∂P,
    x.two ω z = u.distinct a T (Clock.span T z.1) (Clock.span T z.2) ω := by
  have e : Clock.span T (min z.1 z.2) = min (Clock.span T z.1) (Clock.span T z.2) := by
    rcases le_total z.1 z.2 with h | h
    · have hs : Clock.span T z.1 ≤ Clock.span T z.2 := max_le_max (min_le_min le_rfl h) le_rfl
      rw [min_eq_left h, min_eq_left hs]
    · have hs : Clock.span T z.2 ≤ Clock.span T z.1 := max_le_max (min_le_min le_rfl h) le_rfl
      rw [min_eq_right h, min_eq_right hs]
  filter_upwards [x.one_eq z.1, x.one_eq z.2, x.one_eq (min z.1 z.2)] with ω h k l
  rw [x.two_eq, h, k, l, e]
  rfl

variable {Ξ : Type*} [MeasurableSpace Ξ]

def singles (L : ℕ → Ξ → ℝ) (w : Ω × Ξ) : ℝ :=
  ∑ i ∈ Finset.range (x.size w.1), hit (x.age i w.1) (L i w.2)

def ordered (L K : ℕ → Ξ → ℝ) (w : Ω × Ξ) : ℝ :=
  ∑ i ∈ Finset.range (x.size w.1), ∑ j ∈ (Finset.range (x.size w.1)).erase i,
    hit (x.age i w.1) (L i w.2) * hit (x.age j w.1) (K j w.2)

private theorem measurable_hit (L : ℕ → Ξ → ℝ) (h : ∀ i, Measurable (L i)) (i : ℕ) :
    Measurable (fun w : Ω × Ξ ↦ hit (x.age i w.1) (L i w.2)) := by
  simp_rw [hit_eq]
  exact Measurable.ite (measurableSet_lt ((x.measurable_age i).comp measurable_fst)
    ((h i).comp measurable_snd)) measurable_const measurable_const

private theorem variable_sum (f : ℕ → Ω × Ξ → ℝ) (h : ∀ n, Measurable (f n)) :
    Measurable (fun w : Ω × Ξ ↦ f (x.size w.1) w) := by
  have hm : Measurable (fun p : (Ω × Ξ) × ℕ ↦ f p.2 p.1) :=
    measurable_from_prod_countable_left h
  exact hm.comp (measurable_id.prodMk (x.measurable_size.comp measurable_fst))

private theorem size_integrable : Integrable (fun ω ↦ (x.size ω : ℝ)) P := by
  apply (u.first_moment a T).1.congr
  filter_upwards [x.size_eq] with ω h using h.symm

private theorem square_integrable :
    Integrable (fun ω ↦ (x.size ω : ℝ) * (x.size ω : ℝ)) P := by
  apply ((u.second_moment a T).1.add (u.first_moment a T).1).congr
  filter_upwards [x.size_eq] with ω h
  simp only [Pi.add_apply, h]
  ring

private theorem hit_bounds (y d : ℝ) : 0 ≤ hit y d ∧ hit y d ≤ 1 := by
  rw [hit_eq]
  split <;> simp

theorem singles_integrable (R : Measure Ξ) [IsProbabilityMeasure R]
    (L : ℕ → Ξ → ℝ) (h : ∀ i, Measurable (L i)) : Integrable (x.singles L) (P.prod R) := by
  have hm : Measurable (x.singles L) := by
    apply x.variable_sum (fun n w ↦ ∑ i ∈ Finset.range n, hit (x.age i w.1) (L i w.2))
    exact fun n ↦ Finset.measurable_fun_sum _ (fun i _ ↦ x.measurable_hit L h i)
  apply (x.size_integrable.comp_fst R).mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (hit_bounds _ _).1
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range (x.size w.1), (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ (hit_bounds _ _).2
      _ = _ := by simp

theorem ordered_integrable (R : Measure Ξ) [IsProbabilityMeasure R]
    (L K : ℕ → Ξ → ℝ) (h : ∀ i, Measurable (L i)) (k : ∀ i, Measurable (K i)) :
    Integrable (x.ordered L K) (P.prod R) := by
  have hm : Measurable (x.ordered L K) := by
    apply x.variable_sum (fun n w ↦ ∑ i ∈ Finset.range n, ∑ j ∈ (Finset.range n).erase i,
      hit (x.age i w.1) (L i w.2) * hit (x.age j w.1) (K j w.2))
    intro n
    exact Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦
      (x.measurable_hit L h i).mul (x.measurable_hit K k j)
  apply (x.square_integrable.comp_fst R).mono_nonneg hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hit_bounds _ _).1 (hit_bounds _ _).1
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    let n := x.size w.1
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (n : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ _j ∈ (Finset.range n).erase i, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_one₀ (hit_bounds _ _).2 (hit_bounds _ _).1 (hit_bounds _ _).2
          _ ≤ (n : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
            exact Finset.card_erase_le.trans (by simp)
      _ = _ := by simp [n]

variable {R : Measure Ξ} {D : Measure ℝ} [IsProbabilityMeasure D]

private theorem integrable_hit (D : Measure ℝ) [IsProbabilityMeasure D] (y : ℝ) :
    Integrable (hit y) D := (integrable_const (1 : ℝ)).indicator measurableSet_Ioi

theorem average_single (L : ℕ → Ξ → ℝ) (law : ∀ i, HasLaw (L i) D R) (ω : Ω) :
    (∫ ξ, x.singles L (ω, ξ) ∂R) = ∫ d, x.one ω d ∂D := by
  have hs (i : ℕ) := integrable_hit D (x.age i ω)
  let S := Finset.range (x.size ω)
  refine (integral_finsetSum S (fun i _ ↦ (law i).integrable_comp (hs i))).trans ?_
  refine Eq.trans ?_ (integral_finsetSum S (fun i _ ↦ hs i)).symm
  exact Finset.sum_congr rfl fun i _ ↦ (law i).integral_comp (hs i).aestronglyMeasurable

theorem average_pair (L : ℕ → Ξ → ℝ) (law : ∀ i, HasLaw (L i) D R)
    (ind : iIndepFun L R) (ω : Ω) :
    (∫ ξ, x.ordered L L (ω, ξ) ∂R) = ∫ z, x.two ω z ∂D.prod D := by
  letI := ind.isProbabilityMeasure
  let S := Finset.range (x.size ω)
  let f := fun (i j : ℕ) (z : ℝ × ℝ) ↦ hit (x.age i ω) z.1 * hit (x.age j ω) z.2
  have hp (i j : ℕ) : Integrable (f i j) (D.prod D) :=
    (integrable_hit D (x.age i ω)).mul_prod (integrable_hit D (x.age j ω))
  have h (i j : ℕ) (hj : j ∈ S.erase i) : HasLaw (fun ξ ↦ (L i ξ, L j ξ)) (D.prod D) R :=
    (ind.indepFun (Finset.mem_erase.mp hj).1.symm).hasLaw_prod (law i) (law j)
  have hi (i j : ℕ) (hj : j ∈ S.erase i) :
      Integrable (fun ξ ↦ hit (x.age i ω) (L i ξ) * hit (x.age j ω) (L j ξ)) R :=
    (h i j hj).integrable_comp (hp i j)
  refine (integral_finsetSum S (fun i _ ↦ integrable_finsetSum (S.erase i) (hi i))).trans ?_
  refine Eq.trans ?_ (integral_finsetSum S (fun i _ ↦
    integrable_finsetSum (S.erase i) (fun j _ ↦ hp i j))).symm
  apply Finset.sum_congr rfl
  intro i _
  refine (integral_finsetSum (S.erase i) (hi i)).trans ?_
  refine Eq.trans ?_ (integral_finsetSum (S.erase i) (fun j _ ↦ hp i j)).symm
  exact Finset.sum_congr rfl fun j hj ↦ (h i j hj).integral_comp (hp i j).aestronglyMeasurable

def pairs (L : ℕ → Ξ → ℝ) (w : Ω × Ξ) := x.ordered L L w / 2

theorem expectations (L : ℕ → Ξ → ℝ) (hm : ∀ i, Measurable (L i))
    (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    let m := (u.rate : ℝ) * ∫ y in (0 : ℝ)..T, D.real (Set.Ioi y)
    (∫ ω, (x.size ω : ℝ) ∂P) = (u.rate : ℝ) * T ∧
    (∫ w, x.singles L w ∂P.prod R) = m ∧ (∫ w, x.pairs L w ∂P.prod R) = m^2 / 2 := by
  letI := ind.isProbabilityMeasure
  letI := (u.stationary a T).isProbabilityMeasure
  have hi : Integrable (Function.uncurry x.one) (P.prod D) :=
    x.singles_integrable D (fun _ ↦ id) (fun _ ↦ measurable_id)
  have hj : Integrable (Function.uncurry x.two) (P.prod (D.prod D)) :=
    x.ordered_integrable (D.prod D) (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun _ ↦ measurable_fst) (fun _ ↦ measurable_snd)
  obtain ⟨first, second⟩ := u.independent_lengths a T D
  refine ⟨(integral_congr_ae x.size_eq).trans (u.first_moment a T).2, ?_, ?_⟩
  · rw [integral_prod _ (x.singles_integrable R L hm)]
    simp_rw [x.average_single L law]
    rw [integral_integral_swap hi, ← first]
    exact integral_congr_ae (Filter.Eventually.of_forall fun d ↦ integral_congr_ae (x.one_eq d))
  · unfold pairs
    rw [integral_div, integral_prod _ (x.ordered_integrable R L L hm hm)]
    simp_rw [x.average_pair L law ind]
    rw [integral_integral_swap hj, ← second]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ integral_congr_ae (x.two_count z))

end Enumeration

namespace Clock

variable (u : Clock P) (a T : ℝ≥0)

def suffix (s : ℝ≥0) := u.arrivals (a + (T - s)) s

theorem suffix_zero (ω : Ω) : u.suffix a T 0 ω = 0 := by
  have h := u.additive (a + (T - 0)) 0 0 ω
  simp only [add_zero] at h
  unfold suffix
  omega

theorem suffix_add {s t : ℝ≥0} (ht : t ≤ s) (hs : s ≤ T) (ω : Ω) :
    u.suffix a T s ω = u.arrivals (a + (T - s)) (s - t) ω + u.suffix a T t ω := by
  have h := u.additive (a + (T - s)) (s - t) t ω
  rw [suffix_start a ht hs, tsub_add_cancel_of_le ht] at h
  exact h

theorem suffix_mono {s t : ℝ≥0} (ht : t ≤ s) (hs : s ≤ T) (ω : Ω) :
    u.suffix a T t ω ≤ u.suffix a T s ω := by
  rw [u.suffix_add a T ht hs ω]
  exact Nat.le_add_left _ _

theorem suffix_approx {s : ℝ≥0} (hs : s ≤ T) (hpos : 0 < s) :
    ∀ᵐ ω ∂P, ∃ q : ℚ, (q : ℝ).toNNReal < s ∧
      u.suffix a T (q : ℝ).toNNReal ω = u.suffix a T s ω := by
  letI := (u.stationary a T).isProbabilityMeasure
  let bad := {ω | ¬ ∃ q : ℚ, (q : ℝ).toNNReal < s ∧
    u.suffix a T (q : ℝ).toNNReal ω = u.suffix a T s ω}
  rw [ae_iff]
  change P bad = 0
  apply (measureReal_eq_zero_iff (measure_ne_top P bad)).mp
  by_contra h
  have hp := lt_of_le_of_ne (show 0 ≤ P.real bad from measureReal_nonneg) (Ne.symm h)
  have hr : 0 < (u.rate : ℝ) + 1 := by positivity
  obtain ⟨q, hq, hqs⟩ := exists_rat_btwn (show
      max 0 ((s : ℝ) - P.real bad / ((u.rate : ℝ) + 1)) < (s : ℝ) from
    max_lt (NNReal.coe_pos.mpr hpos) (sub_lt_self _ (div_pos hp hr)))
  let t := (q : ℝ).toNNReal
  have et : (t : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (lt_of_le_of_lt (le_max_left _ _) hq).le
  have ht : t < s := NNReal.coe_lt_coe.mp (by rw [et]; exact hqs)
  let b := a + (T - s)
  have sub : bad ⊆ {ω | u.arrivals b (s - t) ω = 0}ᶜ := by
    intro ω hbad hz
    change u.arrivals (a + (T - s)) (s - t) ω = 0 at hz
    exact hbad ⟨q, ht, by rw [u.suffix_add a T ht.le hs ω, hz, zero_add]⟩
  have null : NullMeasurableSet {ω | u.arrivals b (s - t) ω = 0} P :=
    (u.stationary b (s - t)).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have bound := measureReal_mono (μ := P) sub
  rw [measureReal_compl₀ null, probReal_univ, u.silence, NNReal.coe_sub ht.le] at bound
  have hlt : ((s : ℝ) - t) * ((u.rate : ℝ) + 1) < P.real bad := by
    rw [← lt_div_iff₀ hr, et, sub_lt_comm]
    exact lt_of_le_of_lt (le_max_right _ _) hq
  linarith [Real.add_one_le_exp (-((u.rate : ℝ) * ((s : ℝ) - t))), NNReal.coe_lt_coe.mpr ht]

private def countVersion (s : ℝ≥0) : Ω → ℕ :=
  (u.stationary (a + (T - s)) s).aemeasurable.mk (u.suffix a T s)

private theorem countVersion_measurable (s : ℝ≥0) : Measurable (u.countVersion a T s) :=
  (u.stationary (a + (T - s)) s).aemeasurable.measurable_mk

private theorem countVersion_eq (s : ℝ≥0) :
    ∀ᵐ ω ∂P, u.countVersion a T s ω = u.suffix a T s ω :=
  (u.stationary (a + (T - s)) s).aemeasurable.ae_eq_mk.symm

private def threshold (i : ℕ) (q : ℚ) (ω : Ω) : ℝ :=
  if i < u.countVersion a T (q : ℝ).toNNReal ω then ((q : ℝ).toNNReal : ℝ) else (T : ℝ)

def rankAge (i : ℕ) (ω : Ω) : ℝ := ⨅ q : ℚ, u.threshold a T i q ω

theorem rankAge_measurable (i : ℕ) : Measurable (u.rankAge a T i) := by
  refine Measurable.iInf (f := u.threshold a T i) ?_
  intro q
  let t := (q : ℝ).toNNReal
  exact (measurable_of_countable (fun n : ℕ ↦ if i < n then (t : ℝ) else (T : ℝ))).comp
    (u.countVersion_measurable a T t)

private theorem threshold_nonneg (i : ℕ) (q : ℚ) (ω : Ω) : 0 ≤ u.threshold a T i q ω := by
  unfold threshold
  split <;> exact NNReal.zero_le_coe

theorem rankAge_nonneg (i : ℕ) (ω : Ω) : 0 ≤ u.rankAge a T i ω :=
  le_ciInf fun q ↦ u.threshold_nonneg a T i q ω

theorem rankAge_lt {s : ℝ≥0} (hs : s ≤ T) :
    ∀ᵐ ω ∂P, ∀ i, u.rankAge a T i ω < (s : ℝ) ↔ i < u.suffix a T s ω := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h | h
  · subst s
    exact Filter.Eventually.of_forall fun ω i ↦ by
      simp [u.suffix_zero, not_lt_of_ge (u.rankAge_nonneg a T i ω)]
  have versions : ∀ᵐ ω ∂P, ∀ q : ℚ,
      u.countVersion a T (q : ℝ).toNNReal ω = u.suffix a T (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ u.countVersion_eq a T (q : ℝ).toNNReal
  filter_upwards [versions, u.suffix_approx a T hs h] with ω hv hw
  intro i
  constructor
  · intro hi
    obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt (f := fun q ↦ u.threshold a T i q ω) hi
    rw [threshold, hv q] at hq
    split at hq
    · rename_i hcount
      exact hcount.trans_le (u.suffix_mono a T (NNReal.coe_lt_coe.mp hq).le hs ω)
    · exact (not_lt_of_ge (NNReal.coe_le_coe.mpr hs) hq).elim
  · intro hi
    obtain ⟨q, hq, eq⟩ := hw
    have hb : BddBelow (Set.range (fun q ↦ u.threshold a T i q ω)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact u.threshold_nonneg a T i r ω
    apply lt_of_le_of_lt (ciInf_le hb q)
    rw [threshold, hv q, eq, if_pos hi]
    exact NNReal.coe_lt_coe.mpr hq

private def valid : Set Ω :=
  ⋂ i : ℕ, ({ω | u.countVersion a T T ω ≤ i} ∪ {ω | u.rankAge a T i ω < (T : ℝ)})

private theorem valid_measurable : MeasurableSet (u.valid a T) := by
  unfold valid
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.union
  · exact measurableSet_le (u.countVersion_measurable a T T) measurable_const
  · exact measurableSet_lt (u.rankAge_measurable a T i) measurable_const

private def rankSize := (u.valid a T).indicator (u.countVersion a T T)

private theorem rankSize_eq : ∀ᵐ ω ∂P, u.rankSize a T ω = u.suffix a T T ω := by
  filter_upwards [u.rankAge_lt a T le_rfl, u.countVersion_eq a T T] with ω ha hc
  have h : ω ∈ u.valid a T := by
    unfold valid
    apply Set.mem_iInter.mpr
    intro i
    change u.countVersion a T T ω ≤ i ∨ u.rankAge a T i ω < (T : ℝ)
    rcases le_or_gt (u.countVersion a T T ω) i with hi | hi
    · exact Or.inl hi
    · exact Or.inr ((ha i).mpr (hc ▸ hi))
  rw [rankSize, Set.indicator_of_mem h, hc]

private theorem rank_window (ω : Ω) (i : ℕ) (hi : i < u.rankSize a T ω) :
    u.rankAge a T i ω ∈ Set.Ico 0 (T : ℝ) := by
  by_cases h : ω ∈ u.valid a T
  · rw [rankSize, Set.indicator_of_mem h] at hi
    unfold valid at h
    have hiT : u.countVersion a T T ω ≤ i ∨ u.rankAge a T i ω < (T : ℝ) := Set.mem_iInter.mp h i
    exact ⟨u.rankAge_nonneg a T i ω, hiT.resolve_left (not_le.mpr hi)⟩
  · rw [rankSize, Set.indicator_of_notMem h] at hi
    exact (Nat.not_lt_zero _ hi).elim

theorem rank_counts (s : ℝ≥0) (hs : s ≤ T) :
    ∀ᵐ ω ∂P, ∑ i ∈ Finset.range (u.rankSize a T ω), hit (u.rankAge a T i ω) s =
      u.recent a T s ω := by
  filter_upwards [u.rankSize_eq a T, u.rankAge_lt a T hs] with ω hn ha
  have hle := u.suffix_mono a T hs le_rfl ω
  rw [hn]
  calc
    _ = ∑ i ∈ Finset.range (u.suffix a T s ω), hit (u.rankAge a T i ω) s := by
      symm
      apply Finset.sum_subset (Finset.range_mono hle)
      intro i _ hi
      exact (hit_eq _ _).trans (if_neg fun h ↦ hi (Finset.mem_range.mpr ((ha i).mp h)))
    _ = ∑ _i ∈ Finset.range (u.suffix a T s ω), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hit_eq _ _).trans (if_pos ((ha i).mpr (Finset.mem_range.mp hi)))
    _ = _ := by simp [suffix, recent, total]

def enumerate : Enumeration u a T where
  size := u.rankSize a T
  age := u.rankAge a T
  measurable_size := (u.countVersion_measurable a T T).indicator (u.valid_measurable a T)
  measurable_age := u.rankAge_measurable a T
  window := u.rank_window a T
  counts := u.rank_counts a T

theorem expectations {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ}
    {D : Measure ℝ} [IsProbabilityMeasure D] (L : ℕ → Ξ → ℝ) (hm : ∀ i, Measurable (L i))
    (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    let m := (u.rate : ℝ) * ∫ y in (0 : ℝ)..(T : ℝ), D.real (Set.Ioi y)
    (∫ ω, (u.arrivals a T ω : ℝ) ∂P) = (u.rate : ℝ) * T ∧
    (∫ w, (u.enumerate a T).singles L w ∂P.prod R) = m ∧
    (∫ w, (u.enumerate a T).pairs L w ∂P.prod R) = m^2 / 2 :=
  ⟨(u.first_moment a T).2, ((u.enumerate a T).expectations L hm law ind).2⟩

theorem boundary {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ}
    {D : Measure ℝ} [IsProbabilityMeasure D] (L : ℕ → Ξ → ℝ) (hm : ∀ i, Measurable (L i))
    (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) (hz : T = 0 ∨ u.rate = 0) :
    P.real {ω | u.arrivals a T ω = 0} = 1 ∧
    (∫ ω, (u.arrivals a T ω : ℝ) ∂P) = 0 ∧
    (∫ w, (u.enumerate a T).singles L w ∂P.prod R) = 0 ∧
    (∫ w, (u.enumerate a T).pairs L w ∂P.prod R) = 0 := by
  have h := u.expectations a T L hm law ind
  constructor
  · rw [u.silence]
    rcases hz with hT | hr
    · simp [hT]
    · simp [hr]
  · rcases hz with hT | hr
    · simpa [hT] using h
    · simpa [hr] using h

theorem copy_event (hr : 0 < (u.rate : ℝ) * T) :
    let X := u.arrivals a T
    P.real {ω | X ω + X ω = 1} = 0 ∧
    0 < (countLaw (u.rate + u.rate) T).real {1} ∧ ¬ IndepFun X X P := by
  let X := u.arrivals a T
  have he : {ω | X ω + X ω = 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    exact (copied _ hr).1 _
  have hp : 0 < (countLaw (u.rate + u.rate) T).real {1} := by
    rw [countLaw, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_add,
      ← two_mul, mul_assoc]
    exact (copied _ hr).2
  have hz : P.real {ω | X ω + X ω = 1} = 0 := by rw [he]; simp
  refine ⟨hz, hp, ?_⟩
  intro h
  have e := (u.merge u a T h).measureReal_eq (p := fun k ↦ k = 1)
    (show MeasurableSet ({1} : Set ℕ) from measurableSet_singleton 1)
  exact hp.ne (hz.symm.trans e)

private theorem joint (v : Clock P) (h : IndepFun (u.arrivals a T) (v.arrivals a T) P)
    (i j : ℕ) :
    P.real {ω | u.arrivals a T ω = i ∧ v.arrivals a T ω = j} =
      mass (u.rate * (T : ℝ)) i * mass (v.rate * (T : ℝ)) j := by
  have e := congrArg ENNReal.toReal (h.measure_inter_preimage_eq_mul {i} {j}
    (measurableSet_singleton i) (measurableSet_singleton j))
  rw [ENNReal.toReal_mul] at e
  calc
    _ = P.real {ω | u.arrivals a T ω = i} * P.real {ω | v.arrivals a T ω = j} := e
    _ = _ := by simp only [u.count_probability, v.count_probability, mass]

theorem fixed_total (v : Clock P) (hv : v.rate = u.rate)
    (h : IndepFun (u.arrivals a T) (v.arrivals a T) P) (hr : 0 < (u.rate : ℝ) * T) :
    let X := u.arrivals a T
    let Y := v.arrivals a T
    let E := {ω | X ω + Y ω = 1}
    let Q := ProbabilityTheory.cond P E
    0 < P.real E ∧ Q.real {ω | X ω = 1} = 1/2 ∧ Q.real {ω | Y ω = 1} = 1/2 ∧
    Q.real {ω | X ω = 1 ∧ Y ω = 1} = 0 ∧ ¬ IndepFun X Y Q := by
  intro X Y E Q
  let r := (u.rate : ℝ) * T
  have hm : NullMeasurableSet E P :=
    (u.merge v a T h).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 1)
  have massE : P.real E = mass r 1 * mass r 0 + mass r 0 * mass r 1 := by
    have e := (u.merge v a T h).measureReal_eq (p := fun k ↦ k = 1)
      (show MeasurableSet ({1} : Set ℕ) from measurableSet_singleton 1)
    change P.real E = (countLaw (u.rate + v.rate) T).real {1} at e
    rw [e, hv, countLaw, poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_add, add_mul]
    change mass (r + r) 1 = _
    unfold mass
    rw [neg_add, Real.exp_add]
    norm_num
    ring
  have pos : 0 < P.real E := by
    rw [massE]
    have : 0 < r := hr
    unfold mass
    positivity
  have cond (B : Set Ω) : Q.real B = P.real (B ∩ E) / P.real E := by
    simp only [Q, ProbabilityTheory.cond, measureReal_def, Measure.smul_apply,
      Measure.restrict_apply₀' hm, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul]
  have hx : Q.real {ω | X ω = 1} = 1/2 := by
    have ex : {ω | X ω = 1} ∩ E = {ω | X ω = 1 ∧ Y ω = 0} := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    rw [cond, ex, massE]
    unfold X Y
    rw [u.joint a T v h, hv]
    exact (fixed_one r hr).1
  have hy : Q.real {ω | Y ω = 1} = 1/2 := by
    have ey : {ω | Y ω = 1} ∩ E = {ω | X ω = 0 ∧ Y ω = 1} := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
      omega
    rw [cond, ey, massE]
    unfold X Y
    rw [u.joint a T v h, hv]
    exact (fixed_one r hr).2.1
  have hxy : Q.real {ω | X ω = 1 ∧ Y ω = 1} = 0 := by
    have exy : {ω | X ω = 1 ∧ Y ω = 1} ∩ E = ∅ := by
      ext ω
      simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      omega
    rw [cond, exy]
    simp
  refine ⟨pos, hx, hy, hxy, ?_⟩
  intro hind
  have e := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul {1} {1}
    (measurableSet_singleton 1) (measurableSet_singleton 1))
  rw [ENNReal.toReal_mul] at e
  change Q.real {ω | X ω = 1 ∧ Y ω = 1} = Q.real {ω | X ω = 1} * Q.real {ω | Y ω = 1} at e
  rw [hx, hy, hxy] at e
  norm_num at e

end Clock

namespace Enumeration

variable {u : Clock P} {a T : ℝ≥0} (x : Enumeration u a T)

def level (n : ℕ) : Set Ω := {ω | x.size ω = n}

theorem measurable_level (n : ℕ) : MeasurableSet (x.level n) :=
  x.measurable_size (measurableSet_singleton n)

theorem level_mass (n : ℕ) : P.real (x.level n) = mass (u.rate * (T : ℝ)) n := by
  have eq : x.level n =ᵐ[P] {ω | u.arrivals a T ω = n} := by
    filter_upwards [x.size_eq] with ω he
    have h : x.size ω = u.arrivals a T ω := Nat.cast_injective (R := ℝ) he
    exact propext (by simp only [level, Set.mem_ofPred_eq, h])
  simp only [measureReal_congr eq, u.count_probability, mass]

def given (n : ℕ) : Measure Ω := ProbabilityTheory.cond P (x.level n)

theorem given_probability {n : ℕ} (hn : 0 < P.real (x.level n)) :
    IsProbabilityMeasure (x.given n) := by
  letI := (u.stationary a T).isProbabilityMeasure
  exact cond_isProbabilityMeasure (fun h ↦ hn.ne (by simp [measureReal_def, h]))

theorem weighted (n : ℕ) (f : Ω → ℝ) :
    P.real (x.level n) * (∫ ω, f ω ∂x.given n) = ∫ ω in x.level n, f ω ∂P := by
  letI := (u.stationary a T).isProbabilityMeasure
  by_cases h : P (x.level n) = 0
  · rw [Measure.restrict_eq_zero.mpr h]
    simp [measureReal_def, h]
  have hp := mt (measureReal_eq_zero_iff (measure_ne_top P (x.level n))).mp h
  rw [given, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rw [← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem total_expectation (f : Ω → ℝ) (hf : Integrable f P) :
    HasSum (fun n ↦ P.real (x.level n) * (∫ ω, f ω ∂x.given n)) (∫ ω, f ω ∂P) := by
  have hd : Pairwise (fun i j ↦ Disjoint (x.level i) (x.level j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj ↦ hij ((show x.size ω = i from hi).symm.trans hj)
  have he : (⋃ n, x.level n) = Set.univ := by
    exact Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨x.size ω, rfl⟩
  have h := hasSum_integral_iUnion x.measurable_level hd (hf.integrableOn (s := ⋃ n, x.level n))
  rw [he, Measure.restrict_univ] at h
  simp_rw [x.weighted]
  exact h

variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} {D : Measure ℝ} [IsProbabilityMeasure D]

theorem marked_total (L : ℕ → Ξ → ℝ) (hm : ∀ i, Measurable (L i))
    (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    let m := (u.rate : ℝ) * ∫ y in (0 : ℝ)..(T : ℝ), D.real (Set.Ioi y)
    HasSum (fun n ↦ P.real (x.level n) * (∫ ω, ∫ ξ, x.singles L (ω, ξ) ∂R ∂x.given n)) m ∧
    HasSum (fun n ↦ P.real (x.level n) * (∫ ω, ∫ ξ, x.pairs L (ω, ξ) ∂R ∂x.given n)) (m^2/2) := by
  letI := ind.isProbabilityMeasure
  letI := (u.stationary a T).isProbabilityMeasure
  have hs := x.singles_integrable R L hm
  have hp : Integrable (x.pairs L) (P.prod R) := (x.ordered_integrable R L L hm hm).div_const 2
  obtain ⟨_, h₁, h₂⟩ := x.expectations L hm law ind
  rw [integral_prod _ hs] at h₁
  rw [integral_prod _ hp] at h₂
  constructor
  · rw [← h₁]
    exact x.total_expectation _ hs.integral_prod_left
  · rw [← h₂]
    exact x.total_expectation _ hp.integral_prod_left

end Enumeration

private theorem discrete_integral {B : Type*} [Countable B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure B) [IsFiniteMeasure μ] (f : B → ℝ) :
    (∫ b, f b ∂μ) = ∑' b, μ.real {b} * f b := by
  have h := integral_sum_dirac (x := fun b : B ↦ b) (c := fun b ↦ μ {b}) (f := f)
    (fun b ↦ measure_ne_top μ {b})
  simpa only [Measure.sum_smul_dirac, measureReal_def, smul_eq_mul] using h

private theorem poisson_shift {B : Type*} [Countable B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [IsProbabilityMeasure P] {X : Ω → ℕ} {Y : Ω → B}
    {r : ℝ≥0} (hx : HasLaw X (poissonMeasure r) P) (hy : AEMeasurable Y P)
    (hind : IndepFun X Y P) (f : ℕ → B → ℝ) :
    (∫ ω, (X ω : ℝ) * f (X ω) (Y ω) ∂P) = (r : ℝ) * ∫ ω, f (X ω + 1) (Y ω) ∂P := by
  let ν := P.map Y
  letI : IsProbabilityMeasure ν := (hasLaw_map hy).isProbabilityMeasure_iff.mp inferInstance
  have law : HasLaw (fun ω ↦ (X ω, Y ω)) ((poissonMeasure r).prod ν) P :=
    hind.hasLaw_prod hx (hasLaw_map hy)
  let F (z : ℕ × B) := (z.1 : ℝ) * f z.1 z.2
  let G (z : ℕ × B) := f (z.1 + 1) z.2
  have int (g : ℕ × B → ℝ) : (∫ ω, g (X ω, Y ω) ∂P) =
      ∑' z : ℕ × B, mass r z.1 * ν.real {z.2} * g z := by
    refine (law.integral_comp (measurable_of_countable g).aestronglyMeasurable).trans ?_
    rw [discrete_integral]
    apply tsum_congr
    rintro ⟨i, b⟩
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, poissonMeasure_real_singleton]
    <;> rfl
  change (∫ ω, F (X ω, Y ω) ∂P) = (r : ℝ) * (∫ ω, G (X ω, Y ω) ∂P)
  rw [int F, int G]
  let succ (z : ℕ × B) := (z.1 + 1, z.2)
  have inj : Function.Injective succ := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    simpa [succ] using h
  have supp : Function.support (fun z : ℕ × B ↦ mass r z.1 * ν.real {z.2} * F z) ⊆
      Set.range succ := by
    rintro ⟨_ | i, b⟩ h
    · simp [Function.mem_support, F] at h
    · exact ⟨(i, b), rfl⟩
  rw [← inj.tsum_eq supp, ← tsum_mul_left]
  apply tsum_congr
  rintro ⟨i, b⟩
  change mass r (i+1) * ν.real {b} * (((i+1 : ℕ) : ℝ) * f (i+1) b) =
    (r : ℝ) * (mass r i * ν.real {b} * f (i+1) b)
  rw [Nat.cast_succ]
  calc
    _ = mass r (i+1) * ((i : ℝ) + 1) * ν.real {b} * f (i+1) b := by ring
    _ = _ := by rw [mass_step]; ring

namespace Clock
variable (u : Clock P) (a T : ℝ≥0)

theorem suffix_shift {s : ℝ≥0} (hs : s ≤ T) (f : ℕ → ℝ) :
    (∫ ω, u.recent a T s ω * f (u.arrivals a T ω) ∂P) =
      (u.rate : ℝ) * s * ∫ ω, f (u.arrivals a T ω + 1) ∂P := by
  letI := (u.stationary a T).isProbabilityMeasure
  have h := poisson_shift (r := u.rate * s) (u.stationary (a + (T - s)) s)
    (u.stationary a (T - s)).aemeasurable (u.adjacent_indep a (T - s) s).symm
    (fun i j ↦ f (j + i))
  have e (ω : Ω) : u.arrivals a T ω = u.arrivals a (T - s) ω + u.suffix a T s ω := by
    simpa only [suffix, tsub_add_cancel_of_le hs] using u.additive a (T - s) s ω
  simp_rw [e]
  simpa only [recent, total, suffix, NNReal.coe_mul, add_assoc] using h

private theorem triple_indep (b c d : ℝ≥0) :
    IndepFun (u.arrivals (a + b + c) d)
      (fun ω ↦ (u.arrivals a b ω, u.arrivals (a + b) c ω)) P := by
  let starts : Fin 3 → ℝ≥0 := ![a, a + b, a + b + c]
  let widths : Fin 3 → ℝ≥0 := ![b, c, d]
  have disjoint : ∀ i j : Fin 3, i ≠ j →
      starts i + widths i ≤ starts j ∨ starts j + widths j ≤ starts i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [starts, widths] at hij ⊢
  have hm (i : Fin 3) := (u.stationary (starts i) (widths i)).aemeasurable
  exact ((u.independent starts widths disjoint).indepFun_prodMk₀ hm 0 1 2
    (by decide) (by decide)).symm

private theorem distinct_shift_le {s t : ℝ≥0} (ht : t ≤ s) (hs : s ≤ T) (f : ℕ → ℝ) :
    (∫ ω, u.distinct a T s t ω * f (u.arrivals a T ω) ∂P) =
      (u.rate : ℝ) * t * ((u.rate : ℝ) * s * ∫ ω, f (u.arrivals a T ω + 2) ∂P) := by
  letI := (u.stationary a T).isProbabilityMeasure
  let X := u.arrivals a (T - s)
  let Y := u.arrivals (a + (T - s)) (s - t)
  let Z := u.suffix a T t
  have hind : IndepFun Z (fun ω ↦ (X ω, Y ω)) P := by
    have k := u.triple_indep a (T - s) (s - t) t
    rw [suffix_start a ht hs] at k
    exact k
  have hm : AEMeasurable (fun ω ↦ (X ω, Y ω)) P :=
    (u.stationary a (T - s)).aemeasurable.prodMk
      (u.stationary (a + (T - s)) (s - t)).aemeasurable
  have h := poisson_shift (X := Z) (r := u.rate * t) (u.stationary (a + (T - t)) t) hm hind
    (fun i z ↦ ((z.2 : ℝ) + i - 1) * f (z.1 + (z.2 + i)))
  have hS (ω : Ω) : u.suffix a T s ω = Y ω + Z ω := u.suffix_add a T ht hs ω
  have hN (ω : Ω) : u.arrivals a T ω = X ω + (Y ω + Z ω) := by
    have e := u.additive a (T - s) s ω
    rw [tsub_add_cancel_of_le hs] at e
    exact e.trans (congrArg (X ω + ·) (hS ω))
  have hR (ω : Ω) : u.recent a T s ω = (Y ω : ℝ) + Z ω := by
    change (u.suffix a T s ω : ℝ) = _
    rw [hS, Nat.cast_add]
  calc
    _ = ∫ ω, (Z ω : ℝ) * (((Y ω : ℝ) + Z ω - 1) * f (X ω + (Y ω + Z ω))) ∂P := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      change u.distinct a T s t ω * f (u.arrivals a T ω) = _
      simp only [distinct, min_eq_right ht, hN, hR]
      change (((Y ω : ℝ) + Z ω) * Z ω - Z ω) * _ = _
      ring
    _ = (u.rate : ℝ) * t * (∫ ω, u.recent a T s ω * f (u.arrivals a T ω + 1) ∂P) := by
      simpa only [NNReal.coe_mul, Nat.cast_succ, hR, hN, add_assoc, add_sub_cancel_right,
        add_sub_assoc, sub_self, add_zero] using h
    _ = _ := by rw [u.suffix_shift a T hs (fun n ↦ f (n + 1))]

theorem distinct_shift {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) (f : ℕ → ℝ) :
    (∫ ω, u.distinct a T s t ω * f (u.arrivals a T ω) ∂P) =
      ((u.rate : ℝ) * s) * (u.rate * (t : ℝ)) * ∫ ω, f (u.arrivals a T ω + 2) ∂P := by
  rcases le_total t s with h | h
  · rw [u.distinct_shift_le a T h hs f]; ring
  · have e : u.distinct a T s t = u.distinct a T t s := by
      funext ω
      unfold distinct
      rw [mul_comm, min_comm]
    rw [e, u.distinct_shift_le a T h ht f]
    ring

end Clock

namespace Enumeration

variable {u : Clock P} {a T : ℝ≥0} (x : Enumeration u a T)

private def atom (n k : ℕ) : ℝ := if k = n then 1 else 0

private theorem weighted_atom (n : ℕ) (f : Ω → ℝ) :
    P.real (x.level n) * (∫ ω, f ω ∂x.given n) =
      ∫ ω, f ω * atom n (u.arrivals a T ω) ∂P := by
  rw [x.weighted, ← integral_indicator (x.measurable_level n)]
  apply integral_congr_ae
  filter_upwards [x.size_eq] with ω he
  have h : x.size ω = u.arrivals a T ω := Nat.cast_injective (R := ℝ) he
  simp [Set.indicator, level, atom, h]

private theorem given_of_restrict (n : ℕ) {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂P.restrict (x.level n), p ω) : ∀ᵐ ω ∂x.given n, p ω := by
  rw [given, ProbabilityTheory.cond, ae_iff, Measure.smul_apply, ae_iff.mp hp, smul_zero]

theorem given_size (n : ℕ) : ∀ᵐ ω ∂x.given n, x.size ω = n :=
  x.given_of_restrict n (ae_restrict_mem (μ := P) (x.measurable_level n))

theorem given_ae (n : ℕ) {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ ω ∂x.given n, p ω :=
  x.given_of_restrict n (ae_restrict_of_ae hp)

private theorem given_full (n : ℕ) : ∀ᵐ ω ∂x.given n, u.recent a T T ω = n := by
  filter_upwards [x.given_size n, x.given_ae n x.size_eq] with ω hn he
  simpa [Clock.recent, hn] using he.symm

theorem given_suffix {n : ℕ} (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    {s : ℝ≥0} (hs : s ≤ T) :
    (∫ ω, u.recent a T s ω ∂x.given n) = (n : ℝ) * ((s : ℝ) / T) := by
  letI := x.given_probability hn
  have full : (∫ ω, u.recent a T T ω ∂x.given n) = (n : ℝ) := by
    rw [integral_congr_ae (g := fun _ ↦ (n : ℝ)) (x.given_full n)]
    simp
  apply mul_left_cancel₀ hn.ne'
  rw [x.weighted_atom, ← full, ← mul_assoc, x.weighted_atom,
    u.suffix_shift a T hs, u.suffix_shift a T le_rfl]
  field_simp

theorem given_distinct {n : ℕ} (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    (∫ ω, u.distinct a T s t ω ∂x.given n) =
      ((n : ℝ) * (n - (1 : ℝ))) * (((s : ℝ) / T) * ((t : ℝ) / T)) := by
  letI := x.given_probability hn
  have full : (∫ ω, u.distinct a T T T ω ∂x.given n) = (n : ℝ) * (n - (1 : ℝ)) := by
    have h : u.distinct a T T T =ᵐ[x.given n] fun _ ↦ (n : ℝ) * (n - (1 : ℝ)) := by
      filter_upwards [x.given_full n] with ω e
      rw [Clock.distinct, min_self, e]
      ring
    rw [integral_congr_ae h]
    simp
  apply mul_left_cancel₀ hn.ne'
  rw [x.weighted_atom, ← full, ← mul_assoc, x.weighted_atom,
    u.distinct_shift a T hs ht, u.distinct_shift a T le_rfl le_rfl]
  field_simp

theorem given_counts {n : ℕ} (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    (d e : ℝ) :
    (∫ ω, x.one ω d ∂x.given n) = (n : ℝ) * ((Clock.span T d : ℝ) / T) ∧
    (∫ ω, x.two ω (d,e) ∂x.given n) = ((n : ℝ) * (n - (1 : ℝ))) *
      (((Clock.span T d : ℝ) / T) * ((Clock.span T e : ℝ) / T)) := by
  refine ⟨?_, ?_⟩
  · exact (integral_congr_ae (x.given_ae n (x.one_eq d))).trans
      (x.given_suffix hn hT (Clock.span_le T d))
  · exact (integral_congr_ae (x.given_ae n (x.two_count (d,e)))).trans
      (x.given_distinct hn hT (Clock.span_le T d) (Clock.span_le T e))

end Enumeration

namespace Label

variable {n : ℕ}

def mean (f : Equiv.Perm (Fin n) → ℝ) :=
  (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

private theorem mean_sum (S : Finset (Fin n)) (f : Fin n → Equiv.Perm (Fin n) → ℝ) :
    (∑ i ∈ S, mean (f i)) = mean (fun σ ↦ ∑ i ∈ S, f i σ) := by
  unfold mean
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem invariant (f : Equiv.Perm (Fin n) → ℝ) (τ : Equiv.Perm (Fin n)) :
    mean (fun σ ↦ f (σ * τ)) = mean f := by
  unfold mean
  exact congrArg (fun y : ℝ ↦ y / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    (Equiv.sum_comp (Equiv.mulRight τ) f)

theorem single (i : Fin n) (f : Fin n → ℝ) :
    mean (fun σ ↦ f (σ i)) = (∑ k, f k) / n := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have same (j : Fin n) : mean (fun σ ↦ f (σ j)) = mean (fun σ ↦ f (σ i)) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      invariant (fun σ ↦ f (σ i)) (Equiv.swap i j)
  apply (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr
  calc
    _ = ∑ j : Fin n, mean (fun σ ↦ f (σ j)) := by simp_rw [same]; simp [mul_comm]
    _ = mean (fun σ ↦ ∑ j, f (σ j)) := mean_sum _ (fun j σ ↦ f (σ j))
    _ = _ := by
      simp_rw [fun σ : Equiv.Perm (Fin n) ↦ Equiv.sum_comp σ f]
      have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
      simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

theorem pair (i j : Fin n) (hij : i ≠ j) (f g : Fin n → ℝ) :
    mean (fun σ ↦ f (σ i) * g (σ j)) =
      ((∑ k, f k) * (∑ k, g k) - ∑ k, f k * g k) / ((n : ℝ) * (n - (1 : ℝ))) := by
  have hn : 1 < n := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hr : (1 : ℝ) < n := by exact_mod_cast hn
  let F (k : Fin n) (σ : Equiv.Perm (Fin n)) := f (σ i) * g (σ k)
  let h (k : Fin n) := f k * ((∑ l, g l) - g k)
  have same (k : Fin n) (hk : k ∈ Finset.univ.erase i) : mean (F k) = mean (F j) := by
    have hik := (Finset.mem_erase.mp hk).1.symm
    simpa only [F, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hij hik] using invariant (F j) (Equiv.swap j k)
  have row (σ : Equiv.Perm (Fin n)) : (∑ k ∈ Finset.univ.erase i, F k σ) = h (σ i) := by
    have er := Finset.sum_erase_add Finset.univ (fun k ↦ g (σ k)) (Finset.mem_univ i)
    rw [Equiv.sum_comp σ g] at er
    unfold F h
    rw [← Finset.mul_sum, ← er, add_sub_cancel_right]
  have e : ((n : ℝ) - 1) * mean (F j) = (∑ k, h k) / n := by
    calc
      _ = ∑ _k ∈ Finset.univ.erase i, mean (F j) := by
        simp [Finset.card_erase_of_mem, Nat.cast_sub hn.le]
      _ = ∑ k ∈ Finset.univ.erase i, mean (F k) :=
        Finset.sum_congr rfl fun k hk ↦ (same k hk).symm
      _ = mean (fun σ ↦ h (σ i)) := by rw [mean_sum]; simp_rw [row]
      _ = _ := single i h
  have hsum : (∑ k, h k) = (∑ k, f k) * (∑ k, g k) - ∑ k, f k * g k := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [← hsum, div_mul_eq_div_div, ← e]
  exact (mul_div_cancel_left₀ (mean (F j)) (sub_pos.mpr hr).ne').symm

end Label

namespace Enumeration

variable {u : Clock P} {a T : ℝ≥0} (x : Enumeration u a T) {n : ℕ}

def relabel (i : Fin n) (ω : Ω) (σ : Equiv.Perm (Fin n)) := x.age (σ i).val ω

theorem label_single (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    (i : Fin n) (d : ℝ) :
    (∫ ω, Label.mean (fun σ ↦ hit (x.relabel i ω σ) d) ∂x.given n) =
      (Clock.span T d : ℝ) / T := by
  have h : 0 < n := Nat.zero_lt_of_lt i.isLt
  have e : (fun ω ↦ Label.mean (fun σ ↦ hit (x.relabel i ω σ) d)) =ᵐ[x.given n]
      fun ω ↦ x.one ω d / n := by
    filter_upwards [x.given_size n] with ω hw
    rw [one, hw, Finset.sum_range]
    exact Label.single i (fun k ↦ hit (x.age k.val ω) d)
  rw [integral_congr_ae e, integral_div, (x.given_counts hn hT d d).1,
    mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

theorem label_pair (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    (i j : Fin n) (hij : i ≠ j) (d e : ℝ) :
    (∫ ω, Label.mean (fun σ ↦ hit (x.relabel i ω σ) d * hit (x.relabel j ω σ) e) ∂x.given n) =
      ((Clock.span T d : ℝ) / T) * ((Clock.span T e : ℝ) / T) := by
  have h : 1 < n := by
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    omega
  have hr : (1 : ℝ) < n := by exact_mod_cast h
  have hpos : 0 < (n : ℝ) * (n - (1 : ℝ)) := mul_pos (by positivity) (sub_pos.mpr hr)
  have he : (fun ω ↦ Label.mean (fun σ ↦
      hit (x.relabel i ω σ) d * hit (x.relabel j ω σ) e)) =ᵐ[x.given n]
      fun ω ↦ x.two ω (d,e) / ((n : ℝ) * (n - (1 : ℝ))) := by
    filter_upwards [x.given_size n] with ω hw
    have k := Label.pair i j hij (fun k ↦ hit (x.age k.val ω) d) (fun k ↦ hit (x.age k.val ω) e)
    rw [x.two_eq]
    simpa only [relabel, one, hw, Finset.sum_range, hit_min] using k
  rw [integral_congr_ae he, integral_div, (x.given_counts hn hT d e).2,
    mul_div_cancel_left₀ _ hpos.ne']

variable {Ξ : Type*} [MeasurableSpace Ξ] {R : Measure Ξ} {D : Measure ℝ} [IsProbabilityMeasure D]

private def fraction (T : ℝ≥0) (d : ℝ) : ℝ := (Clock.span T d : ℝ) / T

private theorem fraction_measurable (T : ℝ≥0) : Measurable (fraction T) := by
  have hm : Measurable (fun d : ℝ ↦ max (min (T : ℝ) d) 0) :=
    (measurable_const.min measurable_id).max measurable_const
  exact hm.div_const (T : ℝ)

private theorem fraction_mean (T : ℝ≥0) (D : Measure ℝ) [IsProbabilityMeasure D] :
    (∫ d, fraction T d ∂D) = survival (fun y ↦ D.real (Set.Ioi y)) T := by
  unfold fraction survival
  rw [integral_div, Clock.span_integral]

theorem label_survival (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    (L : ℕ → Ξ → ℝ) (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    let p := survival (fun y ↦ D.real (Set.Ioi y)) T
    (∀ i : Fin n, (∫ ξ, ∫ ω, Label.mean (fun σ ↦ hit (x.relabel i ω σ) (L i.val ξ))
      ∂x.given n ∂R) = p) ∧
    ∀ i j : Fin n, i ≠ j → (∫ ξ, ∫ ω, Label.mean (fun σ ↦
      hit (x.relabel i ω σ) (L i.val ξ) * hit (x.relabel j ω σ) (L j.val ξ))
      ∂x.given n ∂R) = p^2 := by
  letI := ind.isProbabilityMeasure
  have hm := fraction_measurable T
  constructor
  · intro i
    simp_rw [x.label_single hn hT i]
    exact ((law i.val).integral_comp hm.aestronglyMeasurable).trans (fraction_mean T D)
  · intro i j hij
    simp_rw [x.label_pair hn hT i j hij]
    have h := (ind.indepFun (show i.val ≠ j.val from fun e ↦ hij (Fin.ext e))).hasLaw_prod
      (law i.val) (law j.val)
    have hpair : Measurable (fun z : ℝ × ℝ ↦ fraction T z.1 * fraction T z.2) :=
      (hm.comp measurable_fst).mul (hm.comp measurable_snd)
    refine (h.integral_comp hpair.aestronglyMeasurable).trans ?_
    rw [integral_prod_mul (fraction T) (fraction T), fraction_mean, pow_two]

private theorem given_integrable {B : Type*} [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] (hn : 0 < P.real (x.level n)) {f : Ω × B → ℝ}
    (hf : Integrable f (P.prod ν)) : Integrable f ((x.given n).prod ν) := by
  letI := (u.stationary a T).isProbabilityMeasure
  have he : P (x.level n) ≠ 0 := fun h ↦ hn.ne (by simp [measureReal_def, h])
  rw [given, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ]
  exact hf.restrict.smul_measure (by simp [he])

theorem given_means (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ))
    (L : ℕ → Ξ → ℝ) (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    let p := survival (fun y ↦ D.real (Set.Ioi y)) T
    (∫ ω, ∫ ξ, x.singles L (ω, ξ) ∂R ∂x.given n) = n * p ∧
    (∫ ω, ∫ ξ, x.pairs L (ω, ξ) ∂R ∂x.given n) = n * ((n : ℝ)-1) / 2 * p^2 := by
  letI := x.given_probability hn
  have hi : Integrable (Function.uncurry x.one) ((x.given n).prod D) :=
    x.given_integrable hn (x.singles_integrable D (fun _ ↦ id) (fun _ ↦ measurable_id))
  have hj : Integrable (Function.uncurry x.two) ((x.given n).prod (D.prod D)) :=
    x.given_integrable hn (x.ordered_integrable (D.prod D) (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd)
      (fun _ ↦ measurable_fst) (fun _ ↦ measurable_snd))
  have h₁ (d : ℝ) : (∫ ω, x.one ω d ∂x.given n) = n * fraction T d :=
    (x.given_counts hn hT d d).1
  have h₂ (z : ℝ × ℝ) : (∫ ω, x.two ω z ∂x.given n) =
      ((n : ℝ) * (n - (1 : ℝ))) * (fraction T z.1 * fraction T z.2) :=
    (x.given_counts hn hT z.1 z.2).2
  constructor
  · simp_rw [x.average_single L law]
    rw [integral_integral_swap hi]
    simp_rw [h₁]
    rw [integral_const_mul, fraction_mean]
  · unfold pairs
    simp_rw [integral_div, x.average_pair L law ind]
    rw [integral_integral_swap hj]
    simp_rw [h₂]
    rw [integral_const_mul, integral_prod_mul (fraction T) (fraction T), fraction_mean]
    ring

theorem unordered_means {B : Type*} [MeasurableSpace B] {Q : Measure B}
    (hn : 0 < P.real (x.level n)) (hT : 0 < (T : ℝ)) (z : Unordered Q T D n)
    (L : ℕ → Ξ → ℝ) (law : ∀ i, HasLaw (L i) D R) (ind : iIndepFun L R) :
    (∫ ω, ∫ ξ, x.singles L (ω, ξ) ∂R ∂x.given n) = (∫ b, z.voices b ∂Q) ∧
    (∫ ω, ∫ ξ, x.pairs L (ω, ξ) ∂R ∂x.given n) = (∫ b, z.dyads b ∂Q) := by
  obtain ⟨hs, hp⟩ := x.given_means hn hT L law ind
  exact ⟨hs.trans (z.means hT).1.symm, hp.trans (z.means hT).2.symm⟩

end Enumeration

end Musiclib.Expectation.Xenakis
