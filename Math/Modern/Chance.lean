import Math.Expectation.Xenakis
import Mathlib.Probability.Moments.Variance

noncomputable section
namespace Musiclib.Modern
open Filter Topology MeasureTheory ProbabilityTheory

variable {S : Type*} [Fintype S]

structure Form (S : Type*) [Fintype S] where
  allowed : S → S → Prop
  q : S → S → ℝ
  legal : ∀ i j, 0 < q i j → allowed i j
  nn : ∀ i j, 0 ≤ q i j
  row : ∀ i, ∑ j, q i j ≤ 1

namespace Form
variable (p : Form S)

def route (R : S → S → Prop) : ℕ → S → S → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, R i k ∧ route R n k j

theorem route_mono {R T : S → S → Prop} (h : ∀ i j, R i j → T i j) (n : ℕ) (i j : S) :
    route R n i j → route T n i j := by
  induction n generalizing i with
  | zero => exact id
  | succ n ih =>
    rintro ⟨k, e, r⟩
    exact ⟨k, h i k e, ih k r⟩

section
variable [DecidableEq S]

def reach : ℕ → S → S → ℝ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j => ∑ k, p.q i k * reach n k j

theorem reach_nonneg (n : ℕ) (i j : S) : 0 ≤ p.reach n i j := by
  induction n generalizing i with
  | zero => rw [reach]; split <;> norm_num
  | succ n ih => exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (p.nn i k) (ih k)

theorem reachable (n : ℕ) (i j : S) :
    0 < p.reach n i j ↔ route (fun u v ↦ 0 < p.q u v) n i j := by
  induction n generalizing i with
  | zero => by_cases h : i = j <;> simp [reach, route, h]
  | succ n ih =>
    rw [reach, route]
    constructor
    · intro h
      by_contra! he
      apply h.not_ge
      apply Finset.sum_nonpos
      intro k _
      rcases (p.nn i k).eq_or_lt with e | e
      · simp [← e]
      exact mul_nonpos_of_nonneg_of_nonpos e.le (not_lt.mp (mt (ih k).mp (he k e)))
    · rintro ⟨k, a, b⟩
      exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (p.nn i u) (p.reach_nonneg n u j))
        ⟨k, Finset.mem_univ _, mul_pos a ((ih k).mpr b)⟩

theorem legal_route (n : ℕ) (i j : S) (h : 0 < p.reach n i j) : route p.allowed n i j :=
  route_mono p.legal n i j ((p.reachable n i j).mp h)

theorem rule_iff (full : ∀ i j, p.allowed i j → 0 < p.q i j) (n : ℕ) (i j : S) :
    0 < p.reach n i j ↔ route p.allowed n i j :=
  ⟨p.legal_route n i j, fun h ↦ (p.reachable n i j).mpr (route_mono full n i j h)⟩

end

def tail : ℕ → S → ℝ
  | 0, _ => 1
  | n + 1, i => ∑ j, p.q i j * tail n j

def path : ℕ → S → Prop
  | 0, _ => True
  | n + 1, i => ∃ j, 0 < p.q i j ∧ path n j

inductive Exit : S → Prop where
  | stop (i) : (∑ j, p.q i j) < 1 → Exit i
  | step (i j) : 0 < p.q i j → Exit j → Exit i

theorem nonneg (n : ℕ) (i : S) : 0 ≤ p.tail n i := by
  induction n generalizing i with
  | zero => simp [tail]
  | succ n ih => exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (p.nn i j) (ih j)

theorem decreasing (i : S) : Antitone (fun n ↦ p.tail n i) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing i with
  | zero => simpa [tail] using p.row i
  | succ n ih =>
    change (∑ j, p.q i j * p.tail (n + 1) j) ≤ ∑ j, p.q i j * p.tail n j
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (p.nn i j)

theorem support (n : ℕ) (i : S) : 0 < p.tail n i ↔ p.path n i := by
  induction n generalizing i with
  | zero => simp [tail, path]
  | succ n ih =>
    rw [tail, path]
    constructor
    · intro h
      by_contra! he
      apply h.not_ge
      apply Finset.sum_nonpos
      intro j _
      rcases (p.nn i j).eq_or_lt with e | e
      · simp [← e]
      exact mul_nonpos_of_nonneg_of_nonpos e.le (not_lt.mp (mt (ih j).mp (he j e)))
    · rintro ⟨j, a, b⟩
      exact Finset.sum_pos' (fun u _ ↦ mul_nonneg (p.nn i u) (p.nonneg n u))
        ⟨j, Finset.mem_univ _, mul_pos a ((ih j).mpr b)⟩

theorem bounded : (∃ n, ∀ i, p.tail n i = 0) ↔ ∃ n, ∀ i, ¬ p.path n i := by
  simp only [← p.support, not_lt]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, fun i ↦ (h i).le⟩,
    fun ⟨n, h⟩ ↦ ⟨n, fun i ↦ le_antisymm (h i) (p.nonneg n i)⟩⟩

theorem loses (i : S) : p.Exit i ↔ ∃ n, p.tail n i < 1 := by
  constructor
  · intro h
    induction h with
    | stop i hi => exact ⟨1, by simpa [tail] using hi⟩
    | step i j e _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, lt_of_lt_of_le ?_ (p.row i)⟩
      rw [tail]
      apply Finset.sum_lt_sum
      · intro u _
        exact mul_le_of_le_one_right (p.nn i u) (p.decreasing u (Nat.zero_le n))
      exact ⟨j, Finset.mem_univ _, mul_lt_of_lt_one_right e hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing i with
    | zero => simp [tail] at hn
    | succ n ih =>
      by_contra h
      apply hn.not_ge
      rw [tail]
      refine le_trans (le_of_not_gt (fun e ↦ h (.stop i e))) ?_
      apply Finset.sum_le_sum
      intro j _
      rcases (p.nn i j).eq_or_lt with e | e
      · simp [← e]
      exact le_mul_of_one_le_right e.le (le_of_not_gt (fun k ↦ h (.step i j e (ih j k))))

theorem blocks {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, p.tail N i ≤ r)
    (k : ℕ) (i : S) : p.tail (k * N) i ≤ r ^ k := by
  induction k generalizing i with
  | zero => simp [tail]
  | succ k ih =>
    have aux (n : ℕ) (j : S) : p.tail (k * N + n) j ≤ p.tail n j * r ^ k := by
      induction n generalizing j with
      | zero => simpa [tail] using ih j
      | succ n step =>
        change (∑ u, p.q j u * p.tail (k * N + n) u) ≤ (∑ u, p.q j u * p.tail n u) * r ^ k
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro u _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (step u) (p.nn j u)
    rw [Nat.succ_mul, pow_succ']
    exact (aux N i).trans (mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr _))

theorem termination : (∀ i, p.Exit i) ↔ ∀ i, Tendsto (fun n ↦ p.tail n i) atTop (𝓝 0) := by
  constructor
  · intro h i
    have hs (j : S) := (p.loses j).mp (h j)
    choose t ht using hs
    let N := Finset.univ.sup t
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (p.tail N)
      ⟨i, Finset.mem_univ _⟩
    have lt : p.tail N j < 1 :=
      lt_of_le_of_lt (p.decreasing j (Finset.le_sup (f := t) (Finset.mem_univ j))) (ht j)
    have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (p.nonneg N j) lt
    rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨k, hk⟩ := (decay.eventually (gt_mem_nhds he)).exists
    filter_upwards [eventually_ge_atTop (k * N)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg n i)]
    exact lt_of_le_of_lt ((p.decreasing i hn).trans
      (p.blocks (p.nonneg N j) (fun u ↦ hj u (Finset.mem_univ _)) k i)) hk
  · intro h i
    exact (p.loses i).mpr ((h i).eventually (gt_mem_nhds zero_lt_one)).exists

def stopAt (n : ℕ) (i : S) := p.tail n i - p.tail (n + 1) i

theorem stop_nonneg (n : ℕ) (i : S) : 0 ≤ p.stopAt n i :=
  sub_nonneg.mpr (p.decreasing i (Nat.le_succ n))

theorem stopped (n : ℕ) (i : S) :
    ∑ k ∈ Finset.range n, p.stopAt k i = 1 - p.tail n i := by
  induction n with
  | zero => simp [tail]
  | succ n ih => rw [Finset.sum_range_succ, ih, stopAt]; ring

theorem total_probability : (∀ i, p.Exit i) ↔
    ∀ i, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, p.stopAt k i) atTop (𝓝 1) := by
  rw [p.termination]
  have c : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro h i
    simpa only [p.stopped, sub_zero] using c.sub (h i)
  · intro h i
    have hlim : Tendsto (fun n ↦ 1 - ∑ k ∈ Finset.range n, p.stopAt k i) atTop (𝓝 0) := by
      simpa using c.sub (h i)
    have he : (fun n ↦ p.tail n i) =
        (fun n ↦ 1 - ∑ k ∈ Finset.range n, p.stopAt k i) := by
      funext n
      rw [p.stopped]
      ring
    rw [he]
    exact hlim

def refrain : Form Bool where
  allowed i _ := i = false
  q i j := if i = false then (if j = false then 1 / 2 else 1 / 4) else 0
  legal i _ h := by cases i <;> norm_num at *
  nn i j := by cases i <;> cases j <;> norm_num
  row i := by cases i <;> norm_num [Fintype.sum_bool]

theorem refrain_coda :
    refrain.reach 1 false false = 1 / 2 ∧ refrain.reach 1 false true = 1 / 4 ∧
    refrain.reach 1 true false = 0 ∧ refrain.stopAt 0 false = 1 / 4 ∧
    refrain.stopAt 1 false = 3 / 8 := by
  norm_num [reach, refrain, stopAt, tail, Fintype.sum_bool]

theorem refrain_terminates : ∀ i, refrain.Exit i := by
  intro i
  cases i with
  | false =>
    exact .step false true (by norm_num [refrain])
      (.stop true (by norm_num [refrain, Fintype.sum_bool]))
  | true => exact .stop true (by norm_num [refrain, Fintype.sum_bool])

def coin : Form Unit where
  allowed _ _ := True
  q _ _ := 1 / 2
  legal _ _ _ := trivial
  nn _ _ := by norm_num
  row _ := by norm_num

theorem unbounded : (∀ i, Tendsto (fun n ↦ coin.tail n i) atTop (𝓝 0)) ∧
    ¬ ∃ n, ∀ i, coin.tail n i = 0 := by
  refine ⟨coin.termination.mp (fun i ↦ .stop i (by norm_num [coin])), ?_⟩
  rw [coin.bounded]
  rintro ⟨n, h⟩
  apply h ()
  clear h
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨(), by norm_num [coin], ih⟩

end Form

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : S → Ω → ℝ}

theorem correlated (h : ∀ i, MemLp (X i) 2 μ) :
    variance (∑ i, X i) μ = ∑ i, ∑ j, covariance (X i) (X j) μ := variance_sum h

theorem independent (h : ∀ i, MemLp (X i) 2 μ)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
  IndepFun.variance_sum (fun i _ ↦ h i) (fun _ _ _ _ e ↦ hi e)

theorem two_clouds {x y : Ω → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ)
    (h : IndepFun x y μ) (equal : variance y μ = variance x μ) :
    variance (x + y) μ = 2 * variance x μ ∧ variance (x + x) μ = 4 * variance x μ := by
  constructor
  · rw [IndepFun.variance_add hx hy h, equal, two_mul]
  · rw [variance_add hx hx, covariance_self hx.aemeasurable]
    ring

theorem duplicate_count {x : Ω → ℝ} (hx : MemLp x 2 μ) (nontrivial : 0 < variance x μ) :
    variance (x + x) μ = 4 * variance x μ ∧ variance (x + x) μ ≠ variance x μ + variance x μ := by
  constructor
  · rw [variance_add hx hx, covariance_self hx.aemeasurable]
    ring
  · rw [variance_add hx hx, covariance_self hx.aemeasurable]
    nlinarith [nontrivial]

end Musiclib.Modern
