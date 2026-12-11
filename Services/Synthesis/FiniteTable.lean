import Syntax.FiniteSynthesis
import Services.IO.ScoreData

/-! # Export the complete evaluated composition domain with exact rational weights -/

namespace Musiclib.Synthesis.FiniteTable
open Lean Musiclib.Core Musiclib.ScoreIO Musiclib.Syntax.FiniteSynthesis

private def rational (x : Duration) : Json := toJson (x.num, x.den)

private def judgment (p : Problem) (c : Candidate) (r : Rule) : Json :=
  match r with
  | .hard name holds test =>
    letI := test p.cantus c
    Json.mkObj [("name", toJson name), ("hard", toJson (decide (holds p.cantus c)))]
  | .soft name w violations => Json.mkObj [("name", toJson name), ("weight", rational w),
      ("count", toJson (violations p.cantus c))]

def table (p : Problem) : Json := toJson (p.domain.map fun c => Json.mkObj [
  ("family", toJson c.family), ("phrases", toJson (c.sections.map fun v => v.events.length)),
  ("range", toJson (p.inRange c)), ("rules", toJson (p.rules.map (judgment p c))),
  ("cost", rational (p.cost c))])

def scoreAt (p : Problem) (index : Nat) : Option ScoreData :=
  p.domain[index]?.map fun c => ScoreData.encode (c.score p.cantus)

end Musiclib.Synthesis.FiniteTable
