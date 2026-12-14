import Syntax.Instruments.PositionChange

namespace Musiclib.Syntax.Instruments.Keyboard.Melodic.PositionChange

def zipped (xs : List Key) : List ℕ :=
  (xs.zip (xs.tail.zip xs.tail.tail)).map fun t ↦ score t.1 t.2.1 t.2.2

theorem zipped_two (a b : Key) (xs : List Key) :
    zipped (a :: b :: xs) = run (.two a b) xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih =>
    change score a b c :: zipped (b :: c :: xs) = score a b c :: run (.two b c) xs
    rw [ih]

theorem zipped_eq (xs : List Key) : zipped xs = run .start xs := by
  match xs with
  | [] | [_] => rfl
  | a :: b :: ys => exact zipped_two a b ys

theorem zipped_sum (xs : List Key) : (zipped xs).sum = (run .start xs).sum := by
  rw [zipped_eq]

theorem two_windows :
    let xs : List Key := [(60,1),(63,0),(66,2),(72,1)]
    zipped xs = [2,1] ∧ run .start xs = [2,1] ∧ (run .start xs).sum = 3 := by
  decide +kernel

end Musiclib.Syntax.Instruments.Keyboard.Melodic.PositionChange
