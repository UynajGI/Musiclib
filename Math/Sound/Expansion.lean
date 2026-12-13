import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
open MeasureTheory AddCircle
namespace Musiclib.Sound.Expansion

abbrev State (T : ℝ) [Fact (0 < T)] := Lp ℂ 2 (haarAddCircle (T := T))

variable {T : ℝ} [Fact (0 < T)]

def Sine (f : State T) := ∀ k : ℤ, fourierCoeff f (-k) = -fourierCoeff f k

def Stopped (f : State T) :=
  (∀ k : ℤ, fourierCoeff f (-k) = fourierCoeff f k) ∧
    ∀ k : ℤ, fourierCoeff f (2 * k) = 0

def energy (f : State T) : ℝ := ∫ x : AddCircle T, ‖f x‖ ^ 2 ∂haarAddCircle

private theorem select_pairs {E : Type} [NormedAddCommGroup E] {a : ℤ → E} {v : E}
    (h : HasSum a v) (j : ℕ → ℕ) (inj : Function.Injective j) (hz : a 0 = 0)
    (off : ∀ n ∉ Set.range j, a n = 0 ∧ a (-(n : ℤ)) = 0) :
    HasSum (fun k ↦ a (j k) + a (-(j k : ℤ))) v := by
  have hp := h.nat_add_neg
  rw [hz, add_zero] at hp
  have zero (n : ℕ) (hn : n ∉ Set.range j) : a n + a (-(n : ℤ)) = 0 := by
    rw [(off n hn).1, (off n hn).2, add_zero]
  exact (inj.hasSum_iff (f := fun n : ℕ ↦ a n + a (-(n : ℤ))) zero).mpr hp

private theorem paired (f : State T) (j : ℕ → ℕ) (inj : Function.Injective j)
    (hz : fourierCoeff f 0 = 0) (off : ∀ n ∉ Set.range j,
      fourierCoeff f n = 0 ∧ fourierCoeff f (-(n : ℤ)) = 0) :
    HasSum (fun k ↦ fourierCoeff f (j k) • fourierLp 2 (j k) +
      fourierCoeff f (-(j k : ℤ)) • fourierLp 2 (-(j k : ℤ))) f ∧
    HasSum (fun k ↦ ‖fourierCoeff f (j k)‖ ^ 2 +
      ‖fourierCoeff f (-(j k : ℤ))‖ ^ 2) (energy f) := by
  constructor
  · refine select_pairs (hasSum_fourier_series_L2 f) j inj (by simp [hz]) ?_
    intro n hn
    simp [(off n hn).1, (off n hn).2]
  · refine select_pairs (hasSum_sq_fourierCoeff f) j inj (by simp [hz]) ?_
    intro n hn
    simp [(off n hn).1, (off n hn).2]

def sineMode (T : ℝ) [Fact (0 < T)] (k : ℕ) : State T :=
  fourierLp 2 (k.succ : ℤ) - fourierLp 2 (-(k.succ : ℤ))

def stoppedMode (T : ℝ) [Fact (0 < T)] (k : ℕ) : State T :=
  fourierLp 2 ((2 * k + 1 : ℕ) : ℤ) + fourierLp 2 (-((2 * k + 1 : ℕ) : ℤ))

theorem sine_expansion (f : State T) (h : Sine f) :
    HasSum (fun k : ℕ ↦ fourierCoeff f k.succ • sineMode T k) f ∧
    HasSum (fun k : ℕ ↦ 2 * ‖fourierCoeff f k.succ‖ ^ 2) (energy f) := by
  have hz : fourierCoeff f 0 = 0 := by
    have he := h 0
    rw [neg_zero] at he
    have hsum : 2 * fourierCoeff f 0 = 0 := by
      rw [two_mul]
      exact (congrArg (· + fourierCoeff f 0) he).trans (neg_add_cancel _)
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have off (n : ℕ) (hn : n ∉ Set.range Nat.succ) :
      fourierCoeff f n = 0 ∧ fourierCoeff f (-(n : ℤ)) = 0 := by
    cases n with
    | zero => simp [hz]
    | succ n => exact (hn ⟨n, rfl⟩).elim
  obtain ⟨hs, he⟩ := paired f Nat.succ Nat.succ_injective hz off
  constructor
  · apply hs.congr_fun
    intro n
    rw [sineMode, smul_sub, h _, neg_smul, sub_eq_add_neg]
  · apply he.congr_fun
    intro n
    rw [h _, norm_neg, two_mul]

theorem stopped_expansion (f : State T) (h : Stopped f) :
    HasSum (fun k : ℕ ↦ fourierCoeff f ((2 * k + 1 : ℕ) : ℤ) • stoppedMode T k) f ∧
    HasSum (fun k : ℕ ↦ 2 * ‖fourierCoeff f ((2 * k + 1 : ℕ) : ℤ)‖ ^ 2) (energy f) := by
  let j : ℕ → ℕ := fun k ↦ 2 * k + 1
  have inj : Function.Injective j := by intro x y e; unfold j at e; omega
  have hz : fourierCoeff f 0 = 0 := by simpa using h.2 0
  have off (n : ℕ) (hn : n ∉ Set.range j) :
      fourierCoeff f n = 0 ∧ fourierCoeff f (-(n : ℤ)) = 0 := by
    have ne : j (n / 2) ≠ n := fun e ↦ hn ⟨_, e⟩
    unfold j at ne
    have ev : (n : ℤ) = 2 * (↑(n / 2) : ℤ) := by omega
    rw [h.1, ev, h.2]
    exact ⟨rfl, rfl⟩
  obtain ⟨hs, he⟩ := paired f j inj hz off
  constructor
  · apply hs.congr_fun
    intro n
    rw [stoppedMode, smul_add, h.1]
  · apply he.congr_fun
    intro n
    rw [h.1, two_mul]

theorem pair_values (T : ℝ) [Fact (0 < T)] (n : ℤ) (x : ℝ) :
    let t := 2 * Real.pi * n * x / T
    fourier n (x : AddCircle T) - fourier (-n) (x : AddCircle T) =
      2 * (Real.sin t : ℂ) * Complex.I ∧
    fourier n (x : AddCircle T) + fourier (-n) (x : AddCircle T) = 2 * (Real.cos t : ℂ) := by
  have he (i : ℤ) : fourier i (x : AddCircle T) =
      Complex.exp (((2 * Real.pi * i * x / T : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  dsimp only
  rw [he, he, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Int.cast_neg, mul_neg, neg_mul, neg_div, Real.sin_neg, Real.cos_neg,
    Complex.ofReal_neg]
  constructor <;> ring

end Musiclib.Sound.Expansion
