import Math.Expectation.Prediction

noncomputable section
namespace Musiclib.Expectation.Prediction
open Musiclib.Cognition.InfoTheory
open scoped Classical

variable {α H ι : Type} [Fintype α] [Fintype H] [Fintype ι]

def selected (m : ContextModel α) (xs : List α) : ℕ → ℕ
  | 0 => 0
  | n+1 => if (m.lookup (xs.reverse.take (n+1)).reverse).isSome then n+1 else selected m xs n

theorem longest (m : ContextModel α) (xs : List α) (n : ℕ) :
    let k := selected m xs n
    k ≤ n ∧ (∀ j, k < j → j ≤ n → m.lookup (xs.reverse.take j).reverse = none) ∧
      (if k = 0 then backoff m xs n = m.fallback
        else m.lookup (xs.reverse.take k).reverse = some (backoff m xs n)) := by
  induction n with
  | zero => exact ⟨le_rfl, fun j h h' ↦ by omega, by simp [selected, backoff]⟩
  | succ n ih =>
    dsimp only at ih ⊢
    cases e : m.lookup (xs.reverse.take (n+1)).reverse with
    | none =>
      simp only [selected, e, Option.isSome_none, Bool.false_eq_true, if_false, backoff,
        Option.getD_none]
      refine ⟨ih.1.trans (Nat.le_succ n), fun j hj hj' ↦ ?_, ih.2.2⟩
      by_cases h : j = n + 1
      · rwa [h]
      exact ih.2.1 j hj (by omega)
    | some p =>
      simp only [selected, e, Option.isSome_some, if_true]
      exact ⟨le_rfl, fun j h h' ↦ by omega, by simp [backoff, e]⟩

def key (m : ContextModel α) (xs : List α) :=
  let k := selected m xs (min m.maxOrder xs.length)
  (k, (xs.reverse.take k).reverse)

theorem key_predict (m : ContextModel α) (xs : List α) :
    predict m xs = if (key m xs).1 = 0 then m.fallback
      else (m.lookup (key m xs).2).getD m.fallback := by
  have eq := (longest m xs (min m.maxOrder xs.length)).2.2
  unfold key predict
  dsimp only
  split at eq
  next h => rw [if_pos h, eq]
  next h => rw [if_neg h, eq, Option.getD_some]

def pool (w : Distribution ι) (p : ι → Distribution α) : Distribution α where
  prob x := ∑ i, w.prob i * (p i).prob x
  nonneg x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.nonneg i) ((p i).nonneg x)
  total := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, Distribution.total]

theorem bounds (w : Distribution ι) (p : ι → Distribution α) (x : α) (a b : ℝ)
    (h : ∀ i, 0 < w.prob i → a ≤ (p i).prob x ∧ (p i).prob x ≤ b) :
    a ≤ (pool w p).prob x ∧ (pool w p).prob x ≤ b := by
  have mass (c : ℝ) : ∑ i, w.prob i * c = c := by rw [← Finset.sum_mul, w.total, one_mul]
  constructor
  · rw [← mass a]
    apply Finset.sum_le_sum
    intro i _
    rcases (w.nonneg i).eq_or_lt with e | hi
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (h i hi).1 hi.le
  rw [← mass b]
  apply Finset.sum_le_sum
  intro i _
  rcases (w.nonneg i).eq_or_lt with e | hi
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i hi).2 hi.le

theorem upper_iff (w : Distribution ι) (p : ι → Distribution α) (x : α) (b : ℝ)
    (h : ∀ i, 0 < w.prob i → (p i).prob x ≤ b) :
    (pool w p).prob x = b ↔ ∀ i, 0 < w.prob i → (p i).prob x = b := by
  have mass : ∑ i, w.prob i * b = b := by rw [← Finset.sum_mul, w.total, one_mul]
  constructor
  · intro eq i hi
    by_contra ne
    have lt : (pool w p).prob x < ∑ j, w.prob j * b := by
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _,
        mul_lt_mul_of_pos_left ((h i hi).lt_of_ne ne) hi⟩
      intro j _
      rcases (w.nonneg j).eq_or_lt with e | hj
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (h j hj) hj.le
    exact lt.ne (eq.trans mass.symm)
  intro eq
  refine Eq.trans ?_ mass
  apply Finset.sum_congr rfl
  intro i _
  rcases (w.nonneg i).eq_or_lt with e | hi
  · simp [← e]
  rw [eq i hi]

def multi (w : Distribution ι) (m : ι → ContextModel α) (view : ι → H → List α) (i : H) :=
  pool w (fun v ↦ predict (m v) (view v i))

def context (m : ι → ContextModel α) (view : ι → H → List α) (i : H) :=
  fun v ↦ key (m v) (view v i)

theorem same_context (w : Distribution ι) (m : ι → ContextModel α) (view : ι → H → List α)
    {i j : H} (h : context m view i = context m view j) : multi w m view i = multi w m view j := by
  unfold multi
  apply congrArg (pool w)
  funext v
  have e : key (m v) (view v i) = key (m v) (view v j) := congrFun h v
  rw [key_predict, key_predict, e]

theorem independent_given (w : Distribution ι) (m : ι → ContextModel α)
    (view : ι → H → List α) (prior : Distribution H) (x : α) (a : Finset H)
    (k : ι → ℕ × List α) :
    let c := Finset.univ.filter (fun i ↦ context m view i = k)
    (∑ i ∈ c ∩ a, prior.prob i * (multi w m view i).prob x) * (∑ i ∈ c, prior.prob i) =
      (∑ i ∈ c ∩ a, prior.prob i) * (∑ i ∈ c, prior.prob i * (multi w m view i).prob x) := by
  intro c
  by_cases hc : c.Nonempty
  · obtain ⟨j, hj⟩ := hc
    have factor (b : Finset H) (hb : b ⊆ c) :
        (∑ i ∈ b, prior.prob i * (multi w m view i).prob x) =
        (∑ i ∈ b, prior.prob i) * (multi w m view j).prob x := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have e : context m view i = context m view j :=
        (Finset.mem_filter.mp (hb hi)).2.trans (Finset.mem_filter.mp hj).2.symm
      rw [same_context w m view e]
    rw [factor _ Finset.inter_subset_left, factor c (Finset.Subset.refl _)]
    ring
  simp [Finset.not_nonempty_iff_eq_empty.mp hc]

end Musiclib.Expectation.Prediction
