import Core.Pitch
import Mathlib.Data.Fin.VecNotation

namespace Musiclib.Syntax.EastAsia.Shakuhachi
open Musiclib.Core

inductive School where
  | tozan | chikuho
  deriving DecidableEq

abbrev OpenHoles := Fin 6

def syllable : School → OpenHoles → String
  | .tozan => !["RO", "TSU", "RE", "CHI", "HA", "HI"]
  | .chikuho => !["FU", "HO", "U", "E", "YA", "I"]

def fingering (s : School) (name : String) : Option OpenHoles :=
  (List.finRange 6).find? fun i ↦ decide (syllable s i = name)

theorem read_back (s : School) : ∀ i : OpenHoles,
    fingering s (syllable s i) = some i := by cases s <;> decide +kernel

def translate (s t : School) (name : String) : Option String :=
  (fingering s name).map (syllable t)

theorem translate_reading (s t : School) (i : OpenHoles) :
    translate s t (syllable s i) = some (syllable t i) := by
  rw [translate, read_back]
  rfl

def holeShift : OpenHoles → ℤ := ![0, 3, 5, 7, 10, 12]

inductive Bend where
  | neutral | meri | kari
  deriving DecidableEq

structure Breath where
  holes : OpenHoles
  overblown : Bool
  bend : Bend
  deriving DecidableEq

def center (base : SpelledPitch) (b : Breath) : ℤ :=
  100 * (base.chromatic + holeShift b.holes + if b.overblown then 12 else 0)

def fits (base : SpelledPitch) (b : Breath) (cents : ℤ) : Bool :=
  match b.bend with
  | .neutral => decide (cents = center base b)
  | .meri => decide (cents < center base b)
  | .kari => decide (center base b < cents)

theorem octave_shift (base : SpelledPitch) (holes : OpenHoles) (bend : Bend) (cents : ℤ) :
    fits base ⟨holes, true, bend⟩ (cents + 1200) = true ↔
      fits base ⟨holes, false, bend⟩ cents = true := by
  cases bend <;> simp [fits, center] <;> omega

def oneEight : SpelledPitch := ⟨.D, 0, 4⟩

theorem readings :
    translate .tozan .chikuho "CHI" = some "E" ∧
    translate .tozan .chikuho "RI" = none ∧
    center oneEight ⟨5, false, .neutral⟩ = center oneEight ⟨0, true, .neutral⟩ ∧
    fits oneEight ⟨3, false, .meri⟩ 6820 = true ∧
    fits oneEight ⟨3, false, .kari⟩ 6820 = false ∧
    fits oneEight ⟨3, false, .kari⟩ 6940 = true := by decide +kernel

end Musiclib.Syntax.EastAsia.Shakuhachi
