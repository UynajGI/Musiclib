import Syntax.Traditions.Singing

namespace Musiclib.Syntax.Traditions.WaiataBreaks
open Singing.Waiata

variable {α : Type}

abbrev AtBreak (a b : List α) (ns : List ℤ) (k : ℕ) :=
  ∃ x y : List (Singing.Waiata.Group α), words x = a ∧ words y = b ∧
    melody (x ++ y) = ns ∧ (melody x).length = k

theorem split_iff (a b : List α) (ns : List ℤ) (k : ℕ) :
    AtBreak a b ns k ↔ k ≤ ns.length ∧ Fits a (ns.take k) ∧ Fits b (ns.drop k) := by
  constructor
  · rintro ⟨x,y,rfl,rfl,rfl,rfl⟩
    rw [show melody (x ++ y) = melody x ++ melody y from List.flatMap_append]
    simp only [List.length_append, List.take_left, List.drop_left]
    exact ⟨Nat.le_add_right _ _, ⟨x,rfl,rfl⟩, ⟨y,rfl,rfl⟩⟩
  rintro ⟨hk,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
  refine ⟨x,y,hx,hy,?_,?_⟩
  · rw [show melody (x ++ y) = melody x ++ melody y from List.flatMap_append, ex, ey]
    exact List.take_append_drop _ _
  rw [ex, List.length_take, min_eq_left hk]

theorem break_iff (a b : List α) (ns : List ℤ) (k : ℕ) :
    AtBreak a b ns k ↔ a.length ≤ k ∧ k + b.length ≤ ns.length ∧
      (a = [] → k = 0) ∧ (b = [] → k = ns.length) := by
  rw [split_iff, fits_iff, fits_iff]
  simp only [← List.length_eq_zero_iff (l := ns.take k),
    ← List.length_eq_zero_iff (l := ns.drop k), List.length_take, List.length_drop]
  constructor
  · rintro ⟨h,⟨ha,ea⟩,hb,eb⟩
    exact ⟨by omega, by omega, fun e ↦ by have := ea e; omega,
      fun e ↦ by have := eb e; omega⟩
  rintro ⟨ha,hb,ea,eb⟩
  exact ⟨by omega, ⟨by omega, fun e ↦ by have := ea e; omega⟩,
    by omega, fun e ↦ by have := eb e; omega⟩

structure Division (α : Type) where
  left : List α
  right : List α
  before : left ≠ []
  after : right ≠ []

variable {β : Type}

def Shared (p : Division α) (q : Division β) (s t : ℤ) (ns : List ℤ) (k : ℕ) :=
  AtBreak p.left p.right ns k ∧ AtBreak q.left q.right (ns.map (· + (t - s))) k

theorem shared_iff (p : Division α) (q : Division β) (s t : ℤ) (ns : List ℤ) (k : ℕ) :
    Shared p q s t ns k ↔ max p.left.length q.left.length ≤ k ∧
      k + max p.right.length q.right.length ≤ ns.length := by
  simp only [Shared, break_iff, List.length_map, p.before, p.after, q.before, q.after,
    false_implies, and_true]
  omega

theorem exists_iff (p : Division α) (q : Division β) (s t : ℤ) (ns : List ℤ) :
    (∃ k, Shared p q s t ns k) ↔ max p.left.length q.left.length +
      max p.right.length q.right.length ≤ ns.length := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨lo,hi⟩ := (shared_iff _ _ _ _ _ _).mp h
    exact (Nat.add_le_add_right lo _).trans hi
  intro h
  exact ⟨_, (shared_iff _ _ _ _ _ _).mpr ⟨le_rfl,h⟩⟩

theorem unique_iff (p : Division α) (q : Division β) (s t : ℤ) (ns : List ℤ) :
    (∃! k, Shared p q s t ns k) ↔ max p.left.length q.left.length +
      max p.right.length q.right.length = ns.length := by
  let m := max p.left.length q.left.length
  let n := max p.right.length q.right.length
  have ok (k : ℕ) : Shared p q s t ns k ↔ m ≤ k ∧ k + n ≤ ns.length := shared_iff _ _ _ _ _ _
  change _ ↔ m + n = ns.length
  constructor
  · rintro ⟨k,h,only⟩
    have hk := (ok k).mp h
    have low := only m ((ok m).mpr ⟨le_rfl,by omega⟩)
    have high := only (ns.length - n) ((ok _).mpr ⟨by omega,by omega⟩)
    omega
  intro h
  refine ⟨m, (ok m).mpr ⟨le_rfl,h.le⟩, ?_⟩
  intro k hk
  have := (ok k).mp hk
  omega

def early : Division String := ⟨["ta"], ["mi","ro"], by decide, by decide⟩
def late : Division String := ⟨["ta","mi"], ["ro"], by decide, by decide⟩

theorem different_stops :
    AtBreak early.left early.right [5,6,5] 1 ∧ AtBreak late.left late.right [8,9,8] 2 ∧
    ¬ (∃ k, Shared early late 5 8 [5,6,5] k) ∧
    (∃! k, Shared early late 5 8 [5,6,6,5] k) ∧
    Shared early late 5 8 [5,6,6,6,5] 2 ∧ Shared early late 5 8 [5,6,6,6,5] 3 := by
  rw [break_iff, break_iff, exists_iff, unique_iff, shared_iff, shared_iff]
  decide +kernel

end Musiclib.Syntax.Traditions.WaiataBreaks
