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

def mass (r : ℝ) (n : ℕ) := Real.exp (-r) * r ^ n / n.factorial

theorem mass_step (r : ℝ) (n : ℕ) :
    mass r (n+1) * ((n : ℝ)+1) = r * mass r n := by
  rw [mass, mass, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private theorem shift_sum {f : ℕ → ℝ} {s : ℝ} (hz : f 0 = 0)
    (hs : HasSum (fun n ↦ f (n+1)) s) : HasSum f s := by
  have h : HasSum f (s + ∑ n ∈ Finset.range 1, f n) := (hasSum_nat_add_iff 1).mp hs
  simpa [hz] using h

open Real in
theorem attacks (r : ℝ) : HasSum (fun n : ℕ ↦ mass r n * n) r := by
  have h : HasSum (fun n : ℕ ↦ mass r n) 1 := by
    convert! (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r)) using 1
    · simp_rw [mass, mul_div_assoc]
    · simp [← exp_eq_exp_ℝ, ← exp_add]
  apply shift_sum (by simp)
  simpa [mass_step] using h.mul_left r

theorem sounding (r p : ℝ) :
    HasSum (fun n : ℕ ↦ mass r n * (n * p)) (r*p) ∧
    HasSum (fun n : ℕ ↦ mass r n * (n * ((n : ℝ)-1) / 2 * p^2)) ((r*p)^2 / 2) := by
  refine ⟨by simpa [mul_assoc] using (attacks r).mul_right p, ?_⟩
  have h : HasSum (fun n : ℕ ↦ mass r n * n * ((n : ℝ)-1)) (r*r) := by
    apply shift_sum (by simp)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mass_step, mul_assoc] using
      (attacks r).mul_left r
  convert h.mul_right (p^2 / 2) using 1
  · funext n; ring
  · ring

theorem Clock.window_mean (u : Clock P) (a t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ P.real {ω | u.arrivals a t ω = n} * n) ((u.rate : ℝ) * t) := by
  simp_rw [u.count_probability]
  exact attacks _

theorem conditional_counts {n : ℕ} (p : ℝ) (onset duration : Fin n → Ω → ℝ) (t : ℝ)
    (positive : ∀ i ω, 0 < duration i ω)
    (alive : Fin n → Set Ω)
    (event : ∀ i, alive i = {ω | onset i ω ≤ t ∧ t < onset i ω + duration i ω})
    (marginal : ∀ i, P.real {ω | onset i ω ≤ t ∧ 0 < duration i ω ∧
      t - onset i ω < duration i ω} = p)
    (ind : ∀ i j, i ≠ j → P.real (alive i ∩ alive j) = P.real (alive i) * P.real (alive j)) :
    (∑ i, P.real (alive i)) = n*p ∧
    (∑ i, ∑ j ∈ Finset.univ.erase i, P.real (alive i ∩ alive j)) / 2 =
      n * ((n : ℝ)-1) / 2 * p^2 := by
  have e (i : Fin n) : P.real (alive i) = p := by
    rw [event, ← marginal i]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, positive, true_and, sub_lt_iff_lt_add, add_comm]
  constructor
  · simp [e]
  have row (i : Fin n) : (∑ j ∈ Finset.univ.erase i, P.real (alive i ∩ alive j)) =
      ((n : ℝ)-1) * p^2 := by
    have hn : 1 ≤ n := by have := i.isLt; omega
    calc
      _ = ∑ _j ∈ Finset.univ.erase i, p*p := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ind i j (Finset.mem_erase.mp hj).1.symm, e, e]
      _ = _ := by simp [Finset.card_erase_of_mem, Nat.cast_sub hn, pow_two]
  simp only [row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def survival (tail : ℝ → ℝ) (t : ℝ) := (∫ x in (0 : ℝ)..t, tail x) / t

def activeRegion : Set (ℝ × ℝ) := {z | z.1 < z.2}

theorem uniform_marks {n : ℕ} (t : ℝ) (D : Measure ℝ) [IsProbabilityMeasure D]
    (mark : Fin n → Ω → ℝ × ℝ)
    (law : ∀ i (s : Set (ℝ × ℝ)), MeasurableSet s →
      P.real (mark i ⁻¹' s) = (∫ x in (0 : ℝ)..t, D.real {d | (x,d) ∈ s}) / t)
    (ind : ∀ i j, i ≠ j → ∀ s u : Set (ℝ × ℝ), MeasurableSet s → MeasurableSet u →
      P.real ((mark i ⁻¹' s) ∩ (mark j ⁻¹' u)) = P.real (mark i ⁻¹' s) * P.real (mark j ⁻¹' u)) :
    let p := survival (fun x ↦ D.real (Set.Ioi x)) t
    (∀ i, P.real (mark i ⁻¹' activeRegion) = p) ∧
    ∀ i j, i ≠ j → P.real ((mark i ⁻¹' activeRegion) ∩ (mark j ⁻¹' activeRegion)) = p^2 := by
  have hm : MeasurableSet activeRegion := measurableSet_lt measurable_fst measurable_snd
  have h (i : Fin n) : P.real (mark i ⁻¹' activeRegion) =
      survival (fun x ↦ D.real (Set.Ioi x)) t := law i activeRegion hm
  refine ⟨h, fun i j hij ↦ ?_⟩
  rw [ind i j hij _ _ hm hm, h, h, pow_two]

theorem marked_pairs (rate t : ℝ) (ht : 0 < t) (tail : ℝ → ℝ) :
    let p := survival tail t
    let m := rate * ∫ x in (0 : ℝ)..t, tail x
    HasSum (fun n : ℕ ↦ mass (rate*t) n * (n * p)) m ∧
    HasSum (fun n : ℕ ↦ mass (rate*t) n * (n * ((n : ℝ)-1) / 2 * p^2)) (m^2 / 2) := by
  have e : rate*t*survival tail t = rate * ∫ x in (0 : ℝ)..t, tail x := by
    rw [survival, mul_assoc, mul_div_cancel₀ _ ht.ne']
  simpa only [e] using sounding (rate*t) (survival tail t)

theorem copied (r : ℝ) (hr : 0 < r) : (∀ n : ℕ, n+n ≠ 1) ∧ 0 < mass (2*r) 1 := by
  exact ⟨by intro n; omega, by simp [mass, Real.exp_pos, hr]⟩

theorem fixed_one (r : ℝ) (hr : 0 < r) :
    let a := mass r 1 * mass r 0
    let b := mass r 0 * mass r 1
    a / (a+b) = 1/2 ∧ b / (a+b) = 1/2 ∧ (0 : ℝ) ≠ a / (a+b) * (b / (a+b)) := by
  intro a b
  have eq : b = a := mul_comm _ _
  have ha : 0 < a := by unfold a mass; positivity
  have e : a / (a+a) = 1/2 := by rw [div_eq_iff (by positivity)]; ring
  rw [eq, e]
  norm_num

end
end Musiclib.Expectation.Xenakis
