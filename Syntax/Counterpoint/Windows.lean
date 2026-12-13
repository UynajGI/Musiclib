import Syntax.Alignment

namespace Musiclib.Syntax.Counterpoint
open Musiclib.Core

structure Window where
  previous : Option Slice
  center : Slice
  following : Option Slice
  deriving DecidableEq

namespace Window

def scan (p : Option Slice) : List Slice → List Window
  | [] => []
  | x :: xs => ⟨p, x, xs.head?⟩ :: scan (some x) xs

def prior (p : Option Slice) : List Slice → Option Slice
  | [] => p
  | x :: xs => prior (some x) xs

theorem prior_eq (p : Option Slice) (xs : List Slice) :
    prior p xs = xs.getLast?.orElse (fun _ ↦ p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [prior, ih]
    cases xs with
    | nil => rfl
    | cons y ys => simp [List.getLast?_cons]

theorem mem_scan (p : Option Slice) (xs : List Slice) (w : Window) :
    w ∈ scan p xs ↔ ∃ l r, xs = l ++ w.center :: r ∧
      w.previous = prior p l ∧ w.following = r.head? := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨l, r, eq, hp, hn⟩)
      · exact ⟨[], xs, rfl, rfl, rfl⟩
      · exact ⟨x :: l, r, congrArg (x :: ·) eq, hp, hn⟩
    · rintro ⟨_ | ⟨a, l⟩, r, eq, hp, hn⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        left
        cases w
        simp_all [prior]
      · obtain ⟨rfl, he⟩ := List.cons.inj eq
        exact Or.inr ⟨l, r, he, hp, hn⟩

abbrev Test := Option Slice → Slice → Option Slice → Bool

def faults (xs : List Slice) (test : Test) :=
  (scan none xs).filter fun w ↦ test w.previous w.center w.following

theorem mem_faults (xs : List Slice) (test : Test) (w : Window) :
    w ∈ faults xs test ↔ (∃ l r, xs = l ++ w.center :: r ∧
      w.previous = l.getLast? ∧ w.following = r.head?) ∧
    test w.previous w.center w.following = true := by
  have hp (l : List Slice) : prior none l = l.getLast? := by
    rw [prior_eq]
    cases l.getLast? <;> rfl
  simp only [faults, List.mem_filter, mem_scan, hp]

theorem no_faults (xs : List Slice) (test : Test) : faults xs test = [] ↔
    ∀ l c r, xs = l ++ c :: r → test l.getLast? c r.head? = false := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h l c r he
    apply Bool.eq_false_iff.mpr
    exact fun ht ↦ h ⟨l.getLast?, c, r.head?⟩
      ((mem_faults _ _ _).mpr ⟨⟨l, r, he, rfl, rfl⟩, ht⟩)
  · intro h w hw
    obtain ⟨⟨l, r, he, hp, hn⟩, ht⟩ := (mem_faults _ _ _).mp hw
    rw [hp, hn, h l _ r he] at ht
    contradiction

theorem index_unique {xs : List TimedEvent} (h : Alignment.Ordered xs)
    {a b : TimedEvent} (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.index = b.index) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | haTail <;> rcases List.mem_cons.mp hb with rfl | hbTail
    · rfl
    · exact ((first b hbTail).2.ne eq).elim
    · exact ((first a haTail).2.ne eq.symm).elim
    · exact ih tail haTail hbTail

theorem same_event {cf cp : Voice} {l c : Slice}
    (hl : l ∈ (CounterpointInput.ofVoices cf cp).slices)
    (hc : c ∈ (CounterpointInput.ofVoices cf cp).slices) :
    l.cp.index = c.cp.index ↔ l.cp = c.cp := by
  have a := (Alignment.mem_align cf cp l).mp hl
  have b := (Alignment.mem_align cf cp c).mp hc
  exact ⟨index_unique (Alignment.ordered cp) a.2.1 b.2.1, congrArg TimedEvent.index⟩

def bounds (i : ℕ) : List ℕ → ℕ × ℕ
  | [] => (i, i)
  | j :: js => (min j (bounds i js).1, max j (bounds i js).2)

theorem bounds_iff (i : ℕ) (js : List ℕ) (a b : ℕ) :
    a ≤ (bounds i js).1 ∧ (bounds i js).2 ≤ b ↔ ∀ j ∈ i :: js, a ≤ j ∧ j ≤ b := by
  induction js with
  | nil => simp [bounds]
  | cons j js ih =>
    simp only [bounds, le_min_iff, max_le_iff, List.forall_mem_cons] at ih ⊢
    exact ⟨fun h ↦ ⟨(ih.mp ⟨h.1.2, h.2.2⟩).1, ⟨h.1.1, h.2.1⟩, (ih.mp ⟨h.1.2, h.2.2⟩).2⟩,
      fun h ↦ ⟨⟨h.2.1.1, (ih.mpr ⟨h.1, h.2.2⟩).1⟩, h.2.1.2, (ih.mpr ⟨h.1, h.2.2⟩).2⟩⟩

def neighbors (w : Window) := w.previous.toList ++ w.following.toList

def interval (voice : Slice → TimedEvent) (w : Window) :=
  bounds (voice w.center).index (w.neighbors.map fun s ↦ (voice s).index)

theorem interval_iff (voice : Slice → TimedEvent) (w : Window) (a b : ℕ) :
    a ≤ (interval voice w).1 ∧ (interval voice w).2 ≤ b ↔
    ∀ s ∈ w.center :: w.neighbors, a ≤ (voice s).index ∧ (voice s).index ≤ b := by
  simp [interval, bounds_iff]

def span (voice : Slice → TimedEvent) (w : Window) :=
  (interval voice w).2 + 1 - (interval voice w).1

def size (w : Window) := span Slice.cf w + span Slice.cp w

def minimize {α : Type} (cost : α → ℕ) (x : α) : List α → α
  | [] => x
  | y :: ys => minimize cost (if cost x ≤ cost y then x else y) ys

theorem minimize_spec {α : Type} (cost : α → ℕ) (x : α) (xs : List α) :
    minimize cost x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, cost (minimize cost x xs) ≤ cost y := by
  induction xs generalizing x with
  | nil => simp [minimize]
  | cons y ys ih =>
    rw [minimize]
    simp only [List.forall_mem_cons] at ih ⊢
    simp only [List.mem_cons] at ih ⊢
    split
    next le => exact ⟨(ih x).1.imp_right Or.inr, (ih x).2.1, (ih x).2.1.trans le, (ih x).2.2⟩
    next lt =>
      exact ⟨Or.inr (ih y).1, (ih y).2.1.trans (le_of_not_ge lt), (ih y).2⟩

def shortest := minimize size

theorem shortest_spec (x : Window) (xs : List Window) :
    shortest x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, (shortest x xs).size ≤ y.size :=
  minimize_spec size x xs

end Window
end Musiclib.Syntax.Counterpoint
