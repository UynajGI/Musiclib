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
    ("soundingTransitions", toJson soundingTransitions),
    ("upperTransitions", toJson upperTransitions)]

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

private def eligible (v : Voice) : Bool :=
  match v.events with
  | .note _ d :: es => decide (0 < d) && es.all fun e ↦ match e with
    | .note _ x => x == d
    | .rest _ => false
  | _ => false

private def fuxRow (n i j : ℕ) (cf cp : Voice) : Json :=
  let kinds : List Species := [.first,.second,.third,.fourth,.fifth]
  let runs := if eligible cf then kinds.map (fun k ↦ profile (speciesRules k) cf cp) else []
  Json.mkObj [("number",toJson n),("cf",toJson i),("cp",toJson j),
    ("eligible",toJson (eligible cf)),("runs",toJson runs)]

def main (args : List String) : IO Unit := do
  let [dir,output] := args.take 2 | throw <| IO.userError "usage: Audit.lean scores out [fux]"
  let (fux, count, catalog) : Option IO.FS.Handle × Nat × Bool ← match args.drop 2 with
    | [] => pure (none,371,true)
    | [path] => pure (some (← IO.FS.Handle.mk path .write),371,true)
    | ["--four",size] => do
      let some n := size.toNat? | throw <| IO.userError "invalid size"
      if n == 0 then throw <| IO.userError "empty corpus"
      pure (none,n,false)
    | _ => throw <| IO.userError "usage: Audit.lean scores out [fux | --four size]"
  let out ← IO.FS.Handle.mk output .write
  for n in [1:count+1] do
    let pad := if n < 10 then "00" else if n < 100 then "0" else ""
    let file := System.FilePath.mk dir / s!"R{pad}{n}.json"
    let .ok score := decode (← IO.FS.readFile file)
      | throw <| IO.userError s!"invalid score: {file}"
    let voices := score.voices.zipIdx
    unless voices.length == (if catalog && n == 150 then 5 else 4) do
      throw <| IO.userError s!"unexpected vocal layout: {file}"
    if let some handle := fux then
      for (cf,i) in voices do
        for (cp,j) in voices do
          if i != j then handle.putStrLn (fuxRow n i j cf cp).compress
    for (cp, upper) in voices do
      for (cf, lower) in voices.drop (upper+1) do
        let row := Json.mkObj [("number", toJson n), ("cf", toJson lower), ("cp", toJson upper),
          ("exposure", exposure cf cp), ("chorale", profile chorale cf cp),
          ("palestrina", profile palestrina cf cp)]
        out.putStrLn row.compress
  out.flush
  if let some handle := fux then handle.flush
