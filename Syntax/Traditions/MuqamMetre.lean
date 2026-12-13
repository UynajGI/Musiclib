import Syntax.Traditions.Muqam

namespace Musiclib.Syntax.Traditions.Muqam2018.Metre
open Musiclib.Syntax.Traditions.RoutesWest

abbrev Entry := Fin 10

def printed : Entry → ℕ × ℕ :=
  ![(4,2), (4,3), (4,4), (8,3), (8,5), (8,6), (8,7), (8,9), (4,5), (4,6)]

def regular (i : Entry) : Bool := decide (i.val < 3)

inductive Order where
  | countFirst | unitFirst
  deriving DecidableEq

def read (o : Order) (i : Entry) : ℕ × ℕ :=
  match o with
  | .countFirst => printed i
  | .unitFirst => (printed i).swap

def pulse (o : Order) (i : Entry) : ℕ := 2520 / (read o i).2

def width (o : Order) (i : Entry) : ℕ := (read o i).1 * pulse o i

theorem grid : ∀ o i, pulse o i * (read o i).2 = 2520 ∧
    0 < pulse o i ∧ 0 < width o i := by
  intro o
  cases o <;> decide +kernel

theorem same_width : ∀ o i j, width o i = width o j ↔
    i = j ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  intro o
  cases o <;> decide +kernel

theorem recover : ∀ o i j, width o i = width o j ∧ pulse o i = pulse o j ↔ i = j := by
  intro o
  cases o <;> decide +kernel

theorem between_orders : ∀ i j, width .countFirst i = width .unitFirst j ↔
    i = 2 ∧ j = 2 := by decide +kernel

def candidates (o : Order) (ticks : ℕ) : List Entry :=
  (List.finRange 10).filter fun i ↦ decide (width o i = ticks)

theorem candidates_iff (o : Order) (ticks : ℕ) (i : Entry) :
    i ∈ candidates o ticks ↔ width o i = ticks := by simp [candidates]

theorem ambiguous (o : Order) :
    candidates o (width o 1) = [1, 5] ∧ regular 1 ∧ ¬ regular 5 ∧
    pulse o 1 = 2 * pulse o 5 := by cases o <;> decide +kernel

def barLines (o : Order) (i : Entry) (t : ℕ) := width o i ∣ t

theorem transition (o : Order) (i j : Entry) (t : ℕ) :
    barLines o i t ∧ barLines o j t ↔ Nat.lcm (width o i) (width o j) ∣ t :=
  Nat.lcm_dvd_iff.symm

theorem substitute (o : Order) (i j : Entry) :
    (∀ xs, fitsCycle (width o i) xs → fitsCycle (width o j) xs) ↔ width o j ∣ width o i :=
  cycle_transfer _ _ (grid o i).2.2 (grid o j).2.2

theorem grouped (o : Order) (i j : Entry) :
    (∀ xs, fitsCycle (width o i) xs ↔ fitsCycle (width o j) xs) ↔
    i = j ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  rw [← same_width o i j]
  constructor
  · intro h
    exact Nat.dvd_antisymm ((substitute o j i).mp (fun xs ↦ (h xs).mpr))
      ((substitute o i j).mp (fun xs ↦ (h xs).mp))
  · intro eq xs
    rw [eq]

inductive Usul where
  | muxammas | saqil

def bars : Usul → ℕ
  | .muxammas => 16
  | .saqil => 24

def period (u : Usul) : ℕ := bars u * (2 * (2520 / 4))

def compatible : Order → Usul → List Entry
  | .countFirst, .muxammas => List.finRange 10
  | .countFirst, .saqil => [0, 1, 2, 5, 8, 9]
  | .unitFirst, .muxammas => [0, 2]
  | .unitFirst, .saqil => [0, 1, 2, 3, 5, 9]

theorem compatible_iff (o : Order) (u : Usul) (i : Entry) :
    i ∈ compatible o u ↔ ∀ xs, fitsCycle (period u) xs → fitsCycle (width o i) xs := by
  rw [cycle_transfer _ _ (by cases u <;> decide +kernel) (grid o i).2.2]
  revert i
  cases o <;> cases u <;> decide +kernel

theorem one_bar (o : Order) (u : Usul) (i : Entry) :
    fitsCycle (width o i) [width o i] ∧ ¬ fitsCycle (period u) [width o i] := by
  unfold fitsCycle
  revert i
  cases o <;> cases u <;> decide +kernel

end Musiclib.Syntax.Traditions.Muqam2018.Metre
