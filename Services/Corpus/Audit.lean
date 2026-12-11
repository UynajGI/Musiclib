import Services.IO.ScoreData
import Syntax.Species

/-! Run the committed counterpoint inspectors on every notated vocal pair. The JSONL
output retains all finding locations. Only the observation denominators are defined here. -/

open Lean Musiclib.Core Musiclib.ScoreIO Musiclib.Syntax Musiclib.Syntax.Counterpoint

private def sounding (s : Slice) : Bool := s.cf.pitch.isSome && s.cp.pitch.isSome

private def exposure (cf cp : Voice) : Json := Id.run do
  let slices := (CounterpointInput.ofVoices cf cp).slices
  let adjacent := slices.zip (slices.drop 1)
  let soundingTransitions := adjacent.countP fun (a, b) => sounding a && sounding b
  let upperTransitions := adjacent.countP fun (a, b) =>
    a.cp.index != b.cp.index && a.cp.pitch.isSome && b.cp.pitch.isSome
  return Json.mkObj [
    ("eventChecks", toJson (cf.events.length + cp.events.length)),
    ("slices", toJson slices.length), ("soundingSlices", toJson (slices.countP sounding)),
    ("soundingTransitions", toJson soundingTransitions), ("upperTransitions", toJson upperTransitions)]

private def profile (rules : CounterpointRuleSet) (cf cp : Voice) : Json := Id.run do
  let findings := rules.inspect cf cp
  let ruleData := rules.rules.map fun rule =>
    let weight : Option Nat := match rule.severity with | .hard => none | .soft w => some w
    let hits := (findings.filter fun f => f.rule == rule.name).map fun f =>
      toJson ((f.time.num, f.time.den), f.cfIndex, f.cpIndex)
    Json.mkObj [("name", toJson rule.name), ("weight", toJson weight), ("hits", toJson hits)]
  return Json.mkObj [("penalty", toJson (penalty findings)),
    ("hard", toJson (findings.countP fun f => f.severity == .hard)), ("rules", toJson ruleData)]

private def decode (raw : String) : Except String Score := do
  let data : ScoreData ← fromJson? (← Json.parse raw)
  data.decode

def main (args : List String) : IO Unit := do
  let [dir, output] := args | throw <| IO.userError "usage: Audit.lean <scores dir> <output.jsonl>"
  let out ← IO.FS.Handle.mk output .write
  for n in [1:372] do
    let pad := if n < 10 then "00" else if n < 100 then "0" else ""
    let file := System.FilePath.mk dir / s!"R{pad}{n}.json"
    let .ok score := decode (← IO.FS.readFile file) | throw <| IO.userError s!"invalid score: {file}"
    let voices := score.voices.zipIdx
    unless voices.length == (if n == 150 then 5 else 4) do
      throw <| IO.userError s!"unexpected vocal layout: {file}"
    for (cp, upper) in voices do
      for (cf, lower) in voices.drop (upper+1) do
        let row := Json.mkObj [("number", toJson n), ("cf", toJson lower), ("cp", toJson upper),
          ("exposure", exposure cf cp), ("chorale", profile chorale cf cp),
          ("palestrina", profile palestrina cf cp)]
        out.putStrLn row.compress
  out.flush
