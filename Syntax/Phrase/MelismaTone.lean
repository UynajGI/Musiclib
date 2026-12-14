import Syntax.Phrase.Lyrics

namespace Musiclib.Syntax.Phrase.Lyrics
open Musiclib.Core Musiclib.Syntax.Instruments

structure Melisma where
  first : Note
  rest : List Note

def Melisma.last (x : Melisma) : Note := x.rest.getLast?.getD x.first

inductive Across where
  | firstFirst | lastLast | lastFirst

def Across.pair (x y : Melisma) : Across → Note × Note
  | .firstFirst => (x.first, y.first)
  | .lastLast => (x.last, y.last)
  | .lastFirst => (x.last, y.first)

def agrees (x y : Melisma) (speechX speechY : ℤ) (mode : Across) : Bool :=
  let pair := mode.pair x y
  decide ((pair.2.pitch.chromatic - pair.1.pitch.chromatic).sign = (speechY - speechX).sign)

def SameDirection (a b c d : ℤ) := (a < b ∧ c < d) ∨ (a = b ∧ c = d) ∨ (a > b ∧ c > d)

theorem agrees_iff (x y : Melisma) (u v : ℤ) (mode : Across) :
    agrees x y u v mode = true ↔
      SameDirection (mode.pair x y).1.pitch.chromatic (mode.pair x y).2.pitch.chromatic u v := by
  have dir (z : ℤ) : z.sign = if 0 < z then 1 else if z < 0 then -1 else 0 := by
    cases z with
    | ofNat n => cases n <;> simp [Int.sign]
    | negSucc n => simp [Int.sign]
  simp only [agrees, decide_eq_true_eq, SameDirection, dir]
  split_ifs <;> omega

theorem one_note (a b : Note) (u v : ℤ) (mode : Across) :
    agrees ⟨a, []⟩ ⟨b, []⟩ u v mode = agrees ⟨a, []⟩ ⟨b, []⟩ u v .firstFirst := by
  cases mode <;> rfl

theorem distinct_observations :
    let x : Melisma := ⟨⟨0, 0, ⟨.C, 0, 4⟩, 0, 1⟩, [⟨0, 1, ⟨.E, 0, 4⟩, 1, 2⟩]⟩
    let y : Melisma := ⟨⟨0, 2, ⟨.D, 0, 4⟩, 2, 3⟩, [⟨0, 3, ⟨.E, 0, 4⟩, 3, 4⟩]⟩
    agrees x y 1 2 .firstFirst = true ∧ agrees x y 1 1 .lastLast = true ∧
      agrees x y 2 1 .lastFirst = true ∧ agrees x y 1 2 .lastFirst = false := by
  decide +kernel

end Musiclib.Syntax.Phrase.Lyrics
