import Math.Expectation.Xenakis
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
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

end Musiclib.Expectation.Xenakis
