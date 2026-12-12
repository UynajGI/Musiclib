import Core.Pitch

namespace Musiclib.Syntax.EastAsia.Gagaku
open Musiclib.Core

inductive Family where
  | ryo | ritsu
  deriving DecidableEq

inductive Choshi where
  | ichikotsu | sojo | taishiki | hyojo | oshiki | banshiki
  deriving DecidableEq

def family : Choshi → Family
  | .ichikotsu | .sojo | .taishiki => .ryo
  | .hyojo | .oshiki | .banshiki => .ritsu

def tonic : Choshi → PitchClass12
  | .ichikotsu => 2
  | .sojo => 7
  | .taishiki | .hyojo => 4
  | .oshiki => 9
  | .banshiki => 11

def degrees : Family → List PitchClass12
  | .ryo => [0, 2, 4, 5, 7, 9, 10]
  | .ritsu => [0, 2, 3, 5, 7, 9, 10]

def scale (m : Choshi) : List PitchClass12 :=
  (degrees (family m)).map fun d ↦ tonic m + d

def move (m n : Choshi) (p : PitchClass12) : PitchClass12 := tonic n + (p - tonic m)

def watashimono (m n : Choshi) (xs : List PitchClass12) : Option (List PitchClass12) :=
  if family m = family n then some (xs.map (move m n)) else none

theorem modal_transfer (m n : Choshi) (h : family m = family n) :
    watashimono m n (scale m) = some (scale n) := by
  simp [watashimono, h, scale, List.map_map, Function.comp_def, move]

theorem move_compose (m n k : Choshi) (p : PitchClass12) :
    move n k (move m n p) = move m k p := by simp [move]

inductive Section where
  | a | b | c
  deriving DecidableEq

def order : ℕ → List Section
  | 0 => [.a, .a, .b, .b]
  | n + 1 => [.a, .a, .b, .b, .c, .c] ++ order n

theorem section_count (n : ℕ) : (order n).length = 6 * n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [order, List.length_append, ih]
    change 6 + (6 * n + 4) = 6 * (n + 1) + 4
    omega

structure Ending where
  part : Section
  bars : ℕ
  pitch : PitchClass12
  deriving DecidableEq

def ending (m : Choshi) (part : Section) : Ending :=
  ⟨part, 8, tonic m + if part = .c then 5 else 0⟩

def sectionPlan (m : Choshi) (extra : Fin 3) : List Ending :=
  (order extra.val).map (ending m)

def etenraku (m : Choshi) (extra : Fin 3) (performance : List Ending) : Bool :=
  decide (family m = .ritsu ∧ performance = sectionPlan m extra)

def moveEnding (m n : Choshi) (e : Ending) : Ending := {e with pitch := move m n e.pitch}

theorem move_plan (m n : Choshi) (extra : Fin 3) :
    (sectionPlan m extra).map (moveEnding m n) = sectionPlan n extra := by
  simp [sectionPlan, List.map_map, Function.comp_def, moveEnding, ending, move]

theorem preserve_etenraku (m n : Choshi) (extra : Fin 3) (xs : List Ending)
    (h : etenraku m extra xs = true) (hn : family n = .ritsu) :
    etenraku n extra (xs.map (moveEnding m n)) = true := by
  simp only [etenraku, decide_eq_true_eq] at h ⊢
  exact ⟨hn, by rw [h.2, move_plan]⟩

theorem readings :
    watashimono .hyojo .oshiki [4, 9, 4] = some [9, 2, 9] ∧
    watashimono .hyojo .taishiki [4, 9, 4] = none ∧
    etenraku .hyojo 0 [⟨.a, 8, 4⟩, ⟨.a, 8, 4⟩, ⟨.b, 8, 4⟩, ⟨.b, 8, 4⟩] = true ∧
    etenraku .hyojo 0 [⟨.a, 8, 4⟩, ⟨.a, 8, 4⟩, ⟨.b, 8, 4⟩, ⟨.b, 8, 9⟩] = false ∧
    etenraku .banshiki 1 (sectionPlan .banshiki 2) = false := by decide +kernel

end Musiclib.Syntax.EastAsia.Gagaku
