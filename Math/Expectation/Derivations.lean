import Math.Expectation.Prediction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Musiclib.Expectation.Prediction.Grammar
open Musiclib.Cognition.InfoTheory Filter Topology
open scoped Classical

variable {S R : Type} [Fintype R] (G : Grammar S R)

abbrev Trace (R : Type) := Σ n : ℕ, Fin (n + 1) → R

def path : (n : ℕ) → S → (Fin (n + 1) → R) → ℝ
  | 0, s, w => (G.rule s).prob (w 0) * (if (G.next s (w 0)).isNone then 1 else 0)
  | n+1, s, w => (G.rule s).prob (w 0) *
      match G.next s (w 0) with
      | none => 0
      | some a => path n a (fun i ↦ w i.succ)

def probability (s : S) (w : Trace R) := G.path w.1 s w.2

theorem path_nonneg (n : ℕ) (s : S) (w : Fin (n+1) → R) : 0 ≤ G.path n s w := by
  induction n generalizing s with
  | zero =>
    rw [path]
    exact mul_nonneg ((G.rule s).nonneg _) (by split <;> simp)
  | succ n ih =>
    rw [path]
    apply mul_nonneg ((G.rule s).nonneg _)
    cases G.next s (w 0) with
    | none => exact le_rfl
    | some a => exact ih a (fun i ↦ w i.succ)

private theorem split_first (n : ℕ) (f : (Fin (n + 1) → R) → ℝ) :
    (∑ w, f w) = ∑ r, ∑ tail : Fin n → R, f (Fin.cons r tail) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ R)) f, Fintype.sum_prod_type]
  rfl

theorem sum_paths (n : ℕ) (s : S) : (∑ w, G.path n s w) = G.finish n s := by
  induction n generalizing s with
  | zero =>
    rw [split_first, finish]
    simp [path]
  | succ n ih =>
    rw [split_first, finish]
    apply Finset.sum_congr rfl
    intro r _
    cases e : G.next s r with
    | none => simp [path, e]
    | some a => simp [path, e, ← Finset.mul_sum, ih]

theorem grouped (s : S) (n : ℕ) :
    HasSum (fun w : Fin (n+1) → R ↦ G.probability s ⟨n, w⟩) (G.finish n s) := by
  rw [← G.sum_paths]
  exact hasSum_fintype _

theorem all_traces (s : S) (h : Tendsto (fun n ↦ G.live n s) atTop (𝓝 0)) :
    HasSum (G.probability s) 1 := by
  have total := G.finite_mass s h
  refine HasSum.sigma_of_hasSum total (G.grouped s) ?_
  refine (summable_sigma_of_nonneg (f := G.probability s)
    (fun w ↦ G.path_nonneg w.1 s w.2)).mpr ⟨fun n ↦ (G.grouped s n).summable, ?_⟩
  have eq (n : ℕ) := (G.grouped s n).tsum_eq
  simp_rw [eq]
  exact total.summable

theorem normalized_iff (s : S) :
    HasSum (G.probability s) 1 ↔ Tendsto (fun n ↦ G.live n s) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, G.all_traces s⟩
  have e (n : ℕ) : G.live n s = 1 - ∑ i ∈ Finset.range n, G.finish i s := by
    induction n with
    | zero => simp [live]
    | succ n ih => rw [Finset.sum_range_succ]; linarith [G.split_mass n s]
  have lim := (h.sigma (G.grouped s)).tendsto_sum_nat
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub lim

def oneStep (p : Distribution R) : Grammar Unit R := ⟨fun _ ↦ p, fun _ _ ↦ none⟩

theorem single_step (p : Distribution R) :
    HasSum ((oneStep p).probability ()) 1 ∧
    (∀ r, (oneStep p).probability () ⟨0, fun _ ↦ r⟩ = p.prob r) ∧
    ∀ (n : ℕ) (w : Fin (n+2) → R), (oneStep p).probability () ⟨n+1, w⟩ = 0 := by
  refine ⟨(oneStep p).all_traces () ?_, ?_, ?_⟩
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n => simp [live, oneStep]
  · intro r
    simp [probability, path, oneStep]
  · intro n w
    simp [probability, path, oneStep]

theorem musical_rules :
    HasSum ((oneStep readings).probability ()) 1 ∧
    (∀ i, (oneStep readings).probability () ⟨0, fun _ ↦ i⟩ = readings.prob i) ∧
    tree 1 ≠ tree 2 ∧ melody (tree 1) = melody (tree 2) ∧
    mode readings 0 ∧ ¬ mode (readings.push scoreOf) (scoreOf 0) :=
  ⟨(single_step readings).1, (single_step readings).2.1, ambiguous.1, ambiguous.2.1,
    merged_readings.1, merged_readings.2.2.2.2⟩

end Musiclib.Expectation.Prediction.Grammar
