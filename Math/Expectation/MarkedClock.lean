import Math.Expectation.Xenakis
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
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
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, u.additive]
    omega
  have h := (u.adjacent_indep a s t).measure_inter_preimage_eq_mul {i} {j}
    (measurableSet_singleton i) (measurableSet_singleton j)
  rw [events, ← show P.real {ω | u.arrivals a s ω = i} = mass (u.rate * (s : ℝ)) i from
    u.count_probability a s i, ← show P.real {ω | u.arrivals (a + s) t ω = j} =
    mass (u.rate * (t : ℝ)) j from u.count_probability (a + s) t j]
  simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal h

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
  field_simp <;> ring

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
  simp only [alive, onset, Set.mem_setOf_eq]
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
    simp only [Set.mem_setOf_eq, x.positive, true_and, sub_lt_iff_lt_add, add_comm]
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

end Musiclib.Expectation.Xenakis
