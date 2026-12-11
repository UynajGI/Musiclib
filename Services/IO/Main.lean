import Services.IO.ScoreData

open Lean Musiclib.ScoreIO in
def main (args : List String) : IO Unit := do
  let score ← match args with
    | ["example"] => pure exampleScore
    | ["normalize"] => do
      let raw ← (← IO.getStdin).readToEnd
      IO.ofExcept do
        let json ← Json.parse raw
        let data : ScoreData ← fromJson? json
        if toJson data != json then throw "fields do not match the ScoreData v1 schema"
        data.decode
    | _ => throw <| IO.userError "usage: Main.lean (example | normalize)"
  IO.println (toJson (ScoreData.encode score)).compress
