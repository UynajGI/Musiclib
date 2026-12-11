import Services.IO.ScoreData

/-! Decode all 371 corpus files with the same ScoreData boundary used by the IO service. -/

open Lean Musiclib.ScoreIO

private def checkScore (raw : String) : Except String Unit := do
  let json ← Json.parse raw
  let data : ScoreData ← fromJson? json
  let score ← data.decode
  unless toJson (ScoreData.encode score) == json do
    throw "score differs from its canonical ScoreData encoding"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "usage: VerifyScores.lean <scores directory>"
  for n in [1:372] do
    let pad := if n < 10 then "00" else if n < 100 then "0" else ""
    let file := System.FilePath.mk dir / s!"R{pad}{n}.json"
    if let .error msg := checkScore (← IO.FS.readFile file) then
      throw <| IO.userError s!"{file}: {msg}"
  IO.println "371 ScoreData files decoded and re-encoded by Lean"
