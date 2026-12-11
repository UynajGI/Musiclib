import Lean

/-! Mandereau et al. (2011), §1, Figure 1 and accompanying paragraph. -/
namespace Tetrachords

abbrev Pitch := Fin 12

def a : List Pitch := [0, 1, 4, 6]
def b : List Pitch := [0, 1, 3, 7]

/-- Each source `s` determines exactly one target `t = s + k` modulo 12.
    Enumerating pitch classes counts each ordered pair once, including the diagonal. -/
def directedCount (pitches : List Pitch) (k : Pitch) : Nat :=
  ((List.finRange 12).filter fun s => pitches.contains s && pitches.contains (s + k)).length

def reportedCount (k : Pitch) : Nat :=
  if k = 0 then 4 else if k = 6 then 2 else 1

end Tetrachords

abbrev PaperClaim : Prop := ∀ k : Tetrachords.Pitch,
  Tetrachords.directedCount Tetrachords.a k = Tetrachords.reportedCount k ∧
  Tetrachords.directedCount Tetrachords.b k = Tetrachords.reportedCount k
