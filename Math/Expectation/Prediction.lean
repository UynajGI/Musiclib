import Math.Expectation.Integration

noncomputable section
namespace Musiclib.Expectation.Prediction
open Musiclib.Cognition.InfoTheory Views Filter Topology
variable {α : Type} [Fintype α]

theorem backoff_source (m : ContextModel α) (xs : List α) (n : ℕ) :
    backoff m xs n = m.fallback ∨ ∃ j ≤ n, 0 < j ∧
      m.lookup (xs.reverse.take j).reverse = some (backoff m xs n) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases e : m.lookup (xs.reverse.take (n+1)).reverse with
    | none =>
      rw [backoff, e, Option.getD_none]
      rcases ih with h | ⟨j, hj, pos, eq⟩
      · exact Or.inl h
      exact Or.inr ⟨j, by omega, pos, eq⟩
    | some p => exact Or.inr ⟨n+1, le_rfl, by omega, by simp [backoff, e]⟩

theorem suffix (m : ContextModel α) (xs ys : List α) (n : ℕ)
    (h : xs.reverse.take n = ys.reverse.take n) : backoff m xs n = backoff m ys n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := congrArg (List.take n) h
    simp only [List.take_take, Nat.min_eq_left (Nat.le_succ n)] at e
    rw [backoff, backoff, h, ih e]

theorem markov (m : ContextModel α) (xs ys : List α)
    (h : xs.reverse.take m.maxOrder = ys.reverse.take m.maxOrder) :
    predict m xs = predict m ys ∧ ∑ x, conditional m xs x = 1 := by
  refine ⟨?_, (predict m xs).total⟩
  have e := congrArg List.length h
  simp only [List.length_take, List.length_reverse] at e
  unfold predict
  rw [e]
  apply suffix
  simpa only [List.take_take, min_eq_left (min_le_left m.maxOrder ys.length)] using
    congrArg (List.take (min m.maxOrder ys.length)) h

theorem mixture (w : Weight) (p q : Distribution α) (x : α) :
    min (p.prob x) (q.prob x) ≤ (blend w p q).prob x ∧
    (blend w p q).prob x ≤ max (p.prob x) (q.prob x) := by
  have b := sub_nonneg.mpr w.bounded.le
  constructor
  · have a := mul_le_mul_of_nonneg_left (min_le_left (p.prob x) (q.prob x)) w.positive.le
    have c := mul_le_mul_of_nonneg_left (min_le_right (p.prob x) (q.prob x)) b
    simp only [blend]; linarith
  · have a := mul_le_mul_of_nonneg_left (le_max_left (p.prob x) (q.prob x)) w.positive.le
    have c := mul_le_mul_of_nonneg_left (le_max_right (p.prob x) (q.prob x)) b
    simp only [blend]; linarith

theorem conditional_independence {ι : Type} [Fintype ι] (m : ContextModel α)
    (prior : Distribution ι) (past : ι → List α) (ref : List α)
    (fixed : ∀ i, (past i).reverse.take m.maxOrder = ref.reverse.take m.maxOrder)
    (i : ι) (x : α) :
    prior.prob i * conditional m (past i) x =
      prior.prob i * ∑ j, prior.prob j * conditional m (past j) x := by
  have e (j : ι) : conditional m (past j) x = conditional m ref x := by
    unfold conditional
    rw [(markov m _ _ (fixed j)).1]
  simp_rw [e]
  rw [← Finset.sum_mul, prior.total, one_mul]

structure Grammar (S R : Type) [Fintype R] where
  rule : S → Distribution R
  next : S → R → Option S

namespace Grammar
variable {S R : Type} [Fintype R] (G : Grammar S R)

def live : ℕ → S → ℝ
  | 0, _ => 1
  | n+1, s => ∑ r, (G.rule s).prob r * ((G.next s r).map (G.live n)).getD 0

def finish : ℕ → S → ℝ
  | 0, s => ∑ r, (G.rule s).prob r * (if (G.next s r).isNone then 1 else 0)
  | n+1, s => ∑ r, (G.rule s).prob r * ((G.next s r).map (G.finish n)).getD 0

theorem split_mass (n : ℕ) (s : S) : G.finish n s + G.live (n+1) s = G.live n s := by
  induction n generalizing s with
  | zero =>
    rw [finish, live, live, ← Finset.sum_add_distrib, ← (G.rule s).total]
    apply Finset.sum_congr rfl
    intro r _
    cases G.next s r <;> simp [live, (G.rule s).total]
  | succ n ih =>
    rw [finish, live, live, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_add]
    cases G.next s r <;> simp [ih]

theorem finite_mass (s : S) (h : Tendsto (fun n ↦ G.live n s) atTop (𝓝 0)) :
    HasSum (fun n ↦ G.finish n s) 1 := by
  have e (n : ℕ) : ∑ i ∈ Finset.range n, G.finish i s = 1 - G.live n s := by
    induction n with
    | zero => simp [live]
    | succ n ih => rw [Finset.sum_range_succ, ih]; linarith [G.split_mass n s]
  have nn (n : ℕ) (a : S) : 0 ≤ G.finish n a := by
    induction n generalizing a with
    | zero =>
      rw [finish]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg ((G.rule a).nonneg r) (by split <;> simp)
    | succ n ih =>
      rw [finish]
      apply Finset.sum_nonneg
      intro r _
      apply mul_nonneg ((G.rule a).nonneg r)
      cases G.next a r <;> simp [ih]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ nn n s)).mpr
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

end Grammar

inductive Parse where
  | note (pitch : ℕ)
  | join (l r : Parse)
  deriving DecidableEq

def melody : Parse → List ℕ
  | .note p => [p]
  | .join l r => melody l ++ melody r

def tree (i : Fin 3) : Parse :=
  if i = 0 then .note 60 else if i = 1 then .join (.join (.note 60) (.note 62)) (.note 64)
  else .join (.note 60) (.join (.note 62) (.note 64))

theorem ambiguous : tree 1 ≠ tree 2 ∧ melody (tree 1) = melody (tree 2) ∧
    (∀ i, scoreOf i = decide (melody (tree i) = [60,62,64])) ∧
    mode readings 0 ∧ ¬ mode (readings.push scoreOf) (scoreOf 0) :=
  ⟨by decide, by decide, by decide, merged_readings.1, merged_readings.2.2.2.2⟩

end Musiclib.Expectation.Prediction
