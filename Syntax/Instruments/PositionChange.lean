import Syntax.Instruments.Fingerings
import Syntax.Instruments.Paths

namespace Musiclib.Syntax.Instruments.Keyboard.Melodic.PositionChange

abbrev Key := ℤ × Finger

def comfort : ℕ → ℕ → Band
  | 0, 1 => ⟨-3, 8⟩
  | 0, 2 => ⟨-2, 10⟩
  | 0, 3 => ⟨-1, 12⟩
  | 0, 4 => ⟨1, 13⟩
  | 1, 2 => ⟨1, 3⟩
  | 1, 3 => ⟨1, 5⟩
  | 1, 4 => ⟨2, 8⟩
  | 2, 3 => ⟨1, 2⟩
  | 2, 4 => ⟨1, 5⟩
  | 3, 4 => ⟨1, 3⟩
  | _, _ => ⟨0, 0⟩

def score (a b c : Key) : ℕ :=
  let (i, j, span) := if a.2 ≤ c.2 then (a.2, c.2, c.1 - a.1) else (c.2, a.2, a.1 - c.1)
  let between := (a.1 < b.1 ∧ b.1 < c.1) ∨ (c.1 < b.1 ∧ b.1 < a.1)
  if (comfort i j).contains span then 0
  else if b.2 = 0 ∧ between ∧ ¬ ((reach i j).getD ⟨0,0⟩).contains span then 2
  else 1

def windows : List Key → List ℕ
  | a :: b :: c :: xs => score a b c :: windows (b :: c :: xs)
  | _ => []

inductive History where
  | start
  | one (a : Key)
  | two (a b : Key)

def transition : History → Key → Option ℕ × History
  | .start, a => (none, .one a)
  | .one a, b => (none, .two a b)
  | .two a b, c => (some (score a b c), .two b c)

def run (s : History) : List Key → List ℕ
  | [] => []
  | x :: xs => (transition s x).1.toList ++ run (transition s x).2 xs

theorem run_two (a b : Key) (xs : List Key) :
    run (.two a b) xs = windows (a :: b :: xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih =>
    change score a b c :: run (.two b c) xs = _
    rw [windows, ih]

theorem scores_eq (xs : List Key) : run .start xs = windows xs := by
  match xs with
  | [] | [_] => rfl
  | a :: b :: ys => exact run_two a b ys

theorem sum_eq (xs : List Key) : (run .start xs).sum = (windows xs).sum := by
  rw [scores_eq]

theorem short (xs : List Key) (h : xs.length < 3) : run .start xs = [] := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega

theorem boundaries :
    score (60,0) (64,1) (67,2) = 0 ∧ score (60,1) (63,0) (65,2) = 1 ∧
    score (60,1) (63,0) (66,2) = 2 ∧ score (66,2) (63,0) (60,1) = 2 ∧
    score (60,1) (60,0) (66,2) = 1 ∧ score (60,2) (65,3) (60,2) = 0 := by
  decide +kernel

end Musiclib.Syntax.Instruments.Keyboard.Melodic.PositionChange
