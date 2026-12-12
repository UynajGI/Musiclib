import Core.Pitch
import Mathlib.Data.Fin.VecNotation

namespace Musiclib.Syntax.EastAsia.Gugak
open Musiclib.Core

inductive Mode where
  | pyeongjo | gyemyeonjo
  deriving DecidableEq

def offset : Mode → Fin 5 → PitchClass12
  | .pyeongjo => ![0, 2, 5, 7, 9]
  | .gyemyeonjo => ![0, 3, 5, 7, 10]

def pitch (m : Mode) (gung : PitchClass12) (i : Fin 5) : PitchClass12 := gung + offset m i

def degree (m : Mode) (gung p : PitchClass12) : Option (Fin 5) :=
  (List.finRange 5).find? fun i ↦ decide (offset m i = p - gung)

theorem degree_pitch (m : Mode) (gung : PitchClass12) (i : Fin 5) :
    degree m gung (pitch m gung i) = some i := by
  have lookup : ∀ j : Fin 5,
      (List.finRange 5).find? (fun k ↦ decide (offset m k = offset m j)) = some j := by
    cases m <;> decide +kernel
  simpa [degree, pitch] using lookup i

theorem unique_degree (m : Mode) (gung : PitchClass12) : Function.Injective (pitch m gung) := by
  intro i j h
  have he := congrArg (degree m gung) h
  simpa only [degree_pitch, Option.some.injEq] using he

def analyze (m : Mode) (gung : PitchClass12) : List PitchClass12 → Option (List (Fin 5))
  | [] => some []
  | p :: ps => do
    let i ← degree m gung p
    let rest ← analyze m gung ps
    pure (i :: rest)

def recast (m n : Mode) (gung target : PitchClass12) (xs : List PitchClass12) :
    Option (List PitchClass12) :=
  (analyze m gung xs).map (List.map (pitch n target))

theorem analyze_pitches (m : Mode) (gung : PitchClass12) (xs : List (Fin 5)) :
    analyze m gung (xs.map (pitch m gung)) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [analyze, degree_pitch, ih]

theorem recast_roundtrip (m n : Mode) (gung target : PitchClass12) (xs : List (Fin 5)) :
    (recast m n gung target (xs.map (pitch m gung))).bind (recast n m target gung) =
      some (xs.map (pitch m gung)) := by
  simp [recast, analyze_pitches]

theorem common_degrees : ∀ i : Fin 5,
    offset .pyeongjo i = offset .gyemyeonjo i ↔ i ∈ ([0, 2, 3] : List (Fin 5)) := by
  decide +kernel

theorem sixth_position :
    recast .pyeongjo .gyemyeonjo 0 0 [0, 2, 5, 7, 9, 7, 5, 0] =
      some [0, 3, 5, 7, 10, 7, 5, 0] ∧
    analyze .pyeongjo 0 [0, 3, 5] = none ∧ analyze .gyemyeonjo 0 [0, 2, 5] = none ∧
    analyze .pyeongjo 0 [0, 5, 7] = analyze .gyemyeonjo 0 [0, 5, 7] := by decide +kernel

end Musiclib.Syntax.EastAsia.Gugak
