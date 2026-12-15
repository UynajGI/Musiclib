import Services.IO.ScoreData

open Lean Musiclib.ScoreIO

/-- Decode the frozen ScoreData v1 payload with the repository's checked decoder. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "usage: Replay.lean SCORE-DATA.json"
  let raw ← IO.FS.readFile path
  let score ← IO.ofExcept do
    let json ← Json.parse raw
    let data : ScoreData ← fromJson? json
    if toJson data != json then throw "fields do not match ScoreData v1 schema"
    if data.version != 1 then throw "unsupported score data version"
    let decoded ← data.decode
    if decoded.voices.isEmpty then throw "score has no voices"
    pure decoded
  IO.println s!"Decoded frozen score: {score.voices.length} voices"
