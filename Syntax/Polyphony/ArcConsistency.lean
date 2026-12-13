import Core.Pitch
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Choose

namespace Musiclib.Syntax.Polyphony.JointChoice

structure Network (V A : Type) where
  edge : V → V → Bool
  compatible : V → V → A → A → Bool

namespace Network

variable {V A : Type} (p : Network V A)

structure Forest (rank : V → ℕ) : Prop where
  earlier : ∀ i j, p.edge i j = true → rank i < rank j
  unique : ∀ i j k, p.edge i k = true → p.edge j k = true → i = j

abbrev Solves (D : V → Finset A) (x : V → A) :=
  (∀ i, x i ∈ D i) ∧ ∀ i j, p.edge i j = true → p.compatible i j (x i) (x j) = true

variable [Fintype V]

def prune (D : V → Finset A) (i : V) : Finset A :=
  (D i).filter fun a ↦
    (∀ j, p.edge i j = true → ∃ b ∈ D j, p.compatible i j a b = true) ∧
    (∀ j, p.edge j i = true → ∃ b ∈ D j, p.compatible j i b a = true)

theorem mem_prune (D : V → Finset A) (i : V) (a : A) : a ∈ p.prune D i ↔
    a ∈ D i ∧ (∀ j, p.edge i j = true → ∃ b ∈ D j, p.compatible i j a b = true) ∧
    (∀ j, p.edge j i = true → ∃ b ∈ D j, p.compatible j i b a = true) := Finset.mem_filter

theorem prune_subset (D : V → Finset A) (i : V) : p.prune D i ⊆ D i :=
  Finset.filter_subset _ _

theorem prune_iff (D : V → Finset A) (x : V → A) : p.Solves (p.prune D) x ↔ p.Solves D x := by
  refine ⟨fun h ↦ ⟨fun i ↦ p.prune_subset D i (h.1 i), h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
  intro i
  exact Finset.mem_filter.mpr ⟨h.1 i, fun j he ↦ ⟨x j, h.1 j, h.2 i j he⟩,
    fun j he ↦ ⟨x j, h.1 j, h.2 j i he⟩⟩

def mass (D : V → Finset A) : ℕ := ∑ i, (D i).card

theorem decrease (D : V → Finset A) (h : p.prune D ≠ D) : mass (p.prune D) < mass D := by
  have changed : ∃ i, p.prune D i ≠ D i := by
    by_contra! eq
    exact h (funext eq)
  obtain ⟨i, hi⟩ := changed
  have hs : p.prune D i ⊂ D i := ⟨p.prune_subset D i, fun he ↦
    hi (le_antisymm (p.prune_subset D i) he)⟩
  exact Finset.sum_lt_sum (s := Finset.univ) (f := fun j ↦ (p.prune D j).card)
    (g := fun j ↦ (D j).card) (fun j _ ↦ Finset.card_le_card (p.prune_subset D j))
    ⟨i, Finset.mem_univ i, Finset.card_lt_card hs⟩

def run : ℕ → (V → Finset A) → V → Finset A
  | 0, D => D
  | n + 1, D => run n (p.prune D)

theorem run_iff (n : ℕ) (D : V → Finset A) (x : V → A) :
    p.Solves (p.run n D) x ↔ p.Solves D x := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih => rw [run, ih, prune_iff]

theorem stable (n : ℕ) (D : V → Finset A) (h : mass D ≤ n) :
    p.prune (p.run n D) = p.run n D := by
  induction n generalizing D with
  | zero =>
    change p.prune D = D
    by_contra ne
    have := p.decrease D ne
    omega
  | succ n ih =>
    rw [run]
    by_cases eq : p.prune D = D
    · have fixed (k : ℕ) : p.run k D = D := by
        induction k with
        | zero => rfl
        | succ k hk => rw [run, eq, hk]
      rw [eq, fixed, eq]
    exact ih _ (by have := p.decrease D eq; omega)

private theorem extend {rank : V → ℕ} (tree : p.Forest rank) {D : V → Finset A}
    (fixed : p.prune D = D) (hne : ∀ i, (D i).Nonempty) (k : ℕ) :
    ∃ x : V → A, (∀ i, x i ∈ D i) ∧
      ∀ i j, rank j < k → p.edge i j = true → p.compatible i j (x i) (x j) = true := by
  classical
  induction k with
  | zero =>
    choose x hx using hne
    exact ⟨x, hx, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨x, hx, ok⟩ := ih
    have chooseNext (j : V) : ∃ b ∈ D j,
        ∀ i, p.edge i j = true → p.compatible i j (x i) b = true := by
      by_cases has : ∃ i, p.edge i j = true
      · obtain ⟨i, he⟩ := has
        have mem : x i ∈ p.prune D i := by rw [fixed]; exact hx i
        obtain ⟨b, hb, valid⟩ := (Finset.mem_filter.mp mem).2.1 j he
        refine ⟨b, hb, fun l hl ↦ ?_⟩
        rw [tree.unique l i j hl he]
        exact valid
      exact ⟨x j, hx j, fun i he ↦ (has ⟨i, he⟩).elim⟩
    choose y hy good using chooseNext
    refine ⟨fun i ↦ if rank i = k then y i else x i, ?_, ?_⟩
    · intro i
      change (if rank i = k then y i else x i) ∈ D i
      split
      · exact hy i
      · exact hx i
    intro i j hj he
    have hi := tree.earlier i j he
    change p.compatible i j (if rank i = k then y i else x i)
      (if rank j = k then y j else x j) = true
    rw [ite_eq_right (show rank i ≠ k by omega)]
    split
    · exact good j i he
    · exact ok i j (by omega) he

theorem complete {rank : V → ℕ} (tree : p.Forest rank) (D : V → Finset A) :
    (∃ x, p.Solves D x) ↔ ∀ i, (p.run (mass D) D i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨x i, ((p.run_iff (mass D) D x).mpr hx).1 i⟩
  intro h
  obtain ⟨x, hx, good⟩ := p.extend tree (p.stable _ D le_rfl) h ((∑ i, rank i) + 1)
  refine ⟨x, (p.run_iff (mass D) D x).mp ⟨hx, fun i j he ↦ good i j ?_ he⟩⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (rank i))
    (Finset.mem_univ j))

def triangle : Network (Fin 3) Bool :=
  ⟨fun i j ↦ decide (i < j), fun _ _ x y ↦ decide (x ≠ y)⟩

theorem odd_cycle :
    let D := fun _ : Fin 3 ↦ (Finset.univ : Finset Bool)
    triangle.prune D = D ∧ (∀ i, (D i).Nonempty) ∧ ¬ ∃ x, triangle.Solves D x := by
  intro D
  refine ⟨?_, fun _ ↦ ⟨false, Finset.mem_univ _⟩, ?_⟩
  · funext i
    ext a
    have valid : a ≠ !a ∧ (!a) ≠ a := by cases a <;> decide
    exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ (triangle.mem_prune D i a).mpr ⟨Finset.mem_univ _,
      fun _ _ ↦ ⟨!a, Finset.mem_univ _, decide_eq_true valid.1⟩,
      fun _ _ ↦ ⟨!a, Finset.mem_univ _, decide_eq_true valid.2⟩⟩⟩
  rintro ⟨x, _, ok⟩
  have h01 : x 0 ≠ x 1 := of_decide_eq_true (ok 0 1 (by decide))
  have h12 : x 1 ≠ x 2 := of_decide_eq_true (ok 1 2 (by decide))
  have h02 : x 0 ≠ x 2 := of_decide_eq_true (ok 0 2 (by decide))
  revert h01 h12 h02
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  cases a <;> cases b <;> cases c <;> decide

open Musiclib.Core

def fifths : Network (Fin 3) PitchClass12 :=
  ⟨fun i j ↦ decide (i.val + 1 = j.val), fun _ _ a b ↦ decide (b = a + 7)⟩

theorem fifths_path :
    let D : Fin 3 → Finset PitchClass12 := ![{0, 2}, {7}, {2, 5}]
    fifths.Forest Fin.val ∧ fifths.prune D 0 = {0} ∧ fifths.prune D 1 = {7} ∧
    fifths.prune D 2 = {2} ∧ fifths.Solves D ![0, 7, 2] := by
  intro D
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j h
    change decide (i.val + 1 = j.val) = true at h
    exact Nat.lt_of_succ_le (of_decide_eq_true h).le
  · intro i j k hi hj
    simp only [fifths, decide_eq_true_eq] at hi hj
    omega
  · unfold D
    decide +kernel

end Network
end Musiclib.Syntax.Polyphony.JointChoice
