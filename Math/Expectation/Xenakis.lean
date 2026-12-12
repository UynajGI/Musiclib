import Math.Expectation.Corpus
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Exponential

namespace Musiclib.Expectation.Xenakis
open Musiclib.Core Musiclib.Expectation.Corpus

structure Grain (τ : Type*) where
  onset : TimePoint
  pitch : SpelledPitch
  timbre : τ
  duration : Duration
  deriving DecidableEq

abbrev Cloud (τ : Type*) := List (Grain τ)

variable {τ κ : Type*}

def window (a b : TimePoint) : Cloud τ → Cloud τ
  | [] => []
  | g :: gs =>
    if a ≤ g.onset ∧ g.onset < b then g :: window a b gs else window a b gs

def count (gs : Cloud τ) (a b : TimePoint) : ℕ := (window a b gs).length

def density (gs : Cloud τ) (a b : TimePoint) : ℚ := (count gs a b : ℚ) / (b - a)

def cell [DecidableEq κ] (mark : Grain τ → κ) (gs : Cloud τ) (a b : TimePoint) (k : κ) : ℕ :=
  hits ((window a b gs).map mark) k

theorem cell_total [DecidableEq κ] [Fintype κ] (mark : Grain τ → κ) (gs : Cloud τ)
    (a b : TimePoint) : ∑ k, cell mark gs a b k = count gs a b := by
  simp only [cell, sum_hits, List.length_map, count]

theorem count_split (gs : Cloud τ) {a b c : TimePoint} (hab : a ≤ b) (hbc : b ≤ c) :
    count gs a c = count gs a b + count gs b c := by
  unfold count
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    by_cases h₁ : a ≤ g.onset
    · by_cases h₂ : g.onset < b
      · have h₃ := h₂.trans_le hbc
        simp only [window, h₁, h₂, h₂.not_ge, h₃, and_true, ite_true, ite_false, List.length_cons]
        omega
      have h₃ := le_of_not_gt h₂
      by_cases h₄ : g.onset < c <;> simp [window, h₁, h₂, h₃, h₄, ih, Nat.add_assoc]
    have h₂ : ¬ b ≤ g.onset := fun h ↦ h₁ (hab.trans h)
    simp [window, h₁, h₂, ih]

theorem density_mass (gs : Cloud τ) {a b : TimePoint} (h : a < b) :
    density gs a b * (b - a) = count gs a b := div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem weighted_density (gs : Cloud τ) {a b c : TimePoint} (hab : a < b) (hbc : b < c) :
    density gs a c * (c - a) = density gs a b * (b - a) + density gs b c * (c - b) := by
  rw [density_mass gs (hab.trans hbc), density_mass gs hab, density_mass gs hbc,
    count_split gs hab.le hbc.le, Nat.cast_add]

def duet : Cloud Bool :=
  [⟨0, ⟨.C, 0, 4⟩, true, 2⟩, ⟨1, ⟨.G, 0, 4⟩, false, 1⟩,
   ⟨1, ⟨.E, 0, 5⟩, true, 1⟩, ⟨2, ⟨.A, 0, 4⟩, false, 1⟩]

theorem adjacent_windows :
    count duet 0 1 = 1 ∧ count duet 1 2 = 2 ∧ density duet 0 2 = 3 / 2 := by decide +kernel

theorem timbre_cells :
    cell Grain.timbre duet 0 1 false = 0 ∧ cell Grain.timbre duet 1 2 false = 1 ∧
    cell Grain.timbre duet 1 2 true = 1 := by decide +kernel

theorem sustained_note_adds_no_attack :
    count (duet ++ [⟨0, ⟨.D, 0, 3⟩, false, 4⟩]) 1 2 = count duet 1 2 := by decide +kernel

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

def countLaw (rate span : ℝ≥0) : Measure ℕ := poissonMeasure (rate * span)

instance (r t : ℝ≥0) : IsProbabilityMeasure (countLaw r t) := by
  unfold countLaw
  infer_instance

theorem increment_convolution (rate s t : ℝ≥0) :
    countLaw rate s ∗ countLaw rate t = countLaw rate (s + t) := by
  unfold countLaw
  rw [poissonMeasure_conv_poissonMeasure, mul_add]

theorem layer_convolution (r s t : ℝ≥0) :
    countLaw r t ∗ countLaw s t = countLaw (r + s) t := by
  unfold countLaw
  rw [poissonMeasure_conv_poissonMeasure, add_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

structure Clock (P : Measure Ω) where
  rate : ℝ≥0
  arrivals : ℝ≥0 → ℝ≥0 → Ω → ℕ
  additive : ∀ a s t ω, arrivals a (s + t) ω = arrivals a s ω + arrivals (a + s) t ω
  stationary : ∀ a t, HasLaw (arrivals a t) (countLaw rate t) P
  independent : ∀ {n : ℕ} (a t : Fin n → ℝ≥0),
    (∀ i j, i ≠ j → a i + t i ≤ a j ∨ a j + t j ≤ a i) →
    iIndepFun (fun i ↦ arrivals (a i) (t i)) P

theorem Clock.merge (u v : Clock P) (a t : ℝ≥0)
    (h : IndepFun (u.arrivals a t) (v.arrivals a t) P) :
    HasLaw (u.arrivals a t + v.arrivals a t) (countLaw (u.rate + v.rate) t) P := by
  rw [← layer_convolution]
  exact h.hasLaw_add (u.stationary a t) (v.stationary a t)

theorem Clock.count_probability (u : Clock P) (a t : ℝ≥0) (n : ℕ) :
    P.real {ω | u.arrivals a t ω = n} =
      Real.exp (-((u.rate : ℝ) * (t : ℝ))) * ((u.rate : ℝ) * (t : ℝ)) ^ n / n.factorial := by
  have h := (u.stationary a t).measureReal_eq (p := fun k ↦ k = n)
    (show MeasurableSet ({n} : Set ℕ) from measurableSet_singleton n)
  change P.real {ω | u.arrivals a t ω = n} = (countLaw u.rate t).real {n} at h
  rw [h, countLaw, poissonMeasure_real_singleton, NNReal.coe_mul]

theorem Clock.silence (u : Clock P) (a t : ℝ≥0) :
    P.real {ω | u.arrivals a t ω = 0} = Real.exp (-((u.rate : ℝ) * (t : ℝ))) := by
  simp [u.count_probability a t 0]

theorem Clock.waiting_time (u : Clock P) (a t : ℝ≥0) (h : 0 < (u.rate : ℝ)) :
    cdf (expMeasure u.rate) t = 1 - P.real {ω | u.arrivals a t ω = 0} := by
  rw [cdf_expMeasure_eq h, u.silence]
  split
  · rfl
  · rename_i ht
    exact (ht t.property).elim

theorem Clock.silence_product (u : Clock P) (a s t : ℝ≥0) :
    P.real {ω | u.arrivals a (s + t) ω = 0} =
      P.real {ω | u.arrivals a s ω = 0} * P.real {ω | u.arrivals (a + s) t ω = 0} := by
  rw [u.silence, u.silence, u.silence, NNReal.coe_add, mul_add, neg_add, Real.exp_add]

end
end Musiclib.Expectation.Xenakis
