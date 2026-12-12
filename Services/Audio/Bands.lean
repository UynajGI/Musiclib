import Syntax.Instruments.Orchestration
import Lean.Data.Json

open Musiclib.Syntax.Instruments Musiclib.Syntax.Instruments.Orchestra

def levels (x : Chair) : List ℕ := [x.part.level 1 0, x.part.level 1 1]

example : levels flute = [1, 3] ∧ levels cello = [2, 2] := by decide +kernel

def main : IO Unit := IO.println (Lean.toJson [levels flute, levels cello]).compress
