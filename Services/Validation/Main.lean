import Services.Validation.Check
import Services.IO.ScoreData

open Lean Musiclib.Core Musiclib.ScoreIO Musiclib.Syntax Musiclib.Syntax.Counterpoint Musiclib.Validation

private def profile : String → Option CounterpointRuleSet
  | "first" => some (speciesRules .first)
  | "second" => some (speciesRules .second)
  | "third" => some (speciesRules .third)
  | "fourth" => some (speciesRules .fourth)
  | "fifth" => some (speciesRules .fifth)
  | "palestrina" => some palestrina
  | "chorale" => some chorale
  | _ => none

private def findingJson (v : Violation) : Json :=
  let weight : Option Nat := match v.severity with | .hard => none | .soft w => some w
  Json.mkObj [("rule",toJson v.rule), ("hard",toJson (v.severity == .hard)), ("weight",toJson weight),
    ("time",toJson (v.time.num,v.time.den)), ("cfIndex",toJson v.cfIndex), ("cpIndex",toJson v.cpIndex)]

def main (args : List String) : IO UInt32 := do
  let [name, cfArg, cpArg, file] := args | throw <| IO.userError "usage: Main.lean PROFILE CF_INDEX CP_INDEX SCORE.json"
  let some rules := profile name | throw <| IO.userError s!"unknown profile: {name}"
  let some cfIndex := cfArg.toNat? | throw <| IO.userError "expected a natural cantus index"
  let some cpIndex := cpArg.toNat? | throw <| IO.userError "expected a natural counterpoint index"
  if cfIndex == cpIndex then throw <| IO.userError "select distinct voices"
  let raw ← IO.FS.readFile file
  let score ← IO.ofExcept (do
    let json ← Json.parse raw
    let data : ScoreData ← fromJson? json
    unless toJson data == json do throw "fields do not match the ScoreData v1 schema"
    data.decode)
  let some cf := score.voices[cfIndex]? | throw <| IO.userError s!"missing cantus voice {cfIndex}"
  let some cp := score.voices[cpIndex]? | throw <| IO.userError s!"missing counterpoint voice {cpIndex}"
  let r := inspect rules cf cp
  IO.println (Json.mkObj [("accepted",toJson r.accepted), ("penalty",toJson r.softPenalty),
    ("findings",toJson (r.findings.map findingJson))]).compress
  return if r.accepted then 0 else 2
