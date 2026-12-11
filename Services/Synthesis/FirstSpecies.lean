import Syntax.Species
import Services.IO.ScoreData

namespace Musiclib.Synthesis
open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint Musiclib.ScoreIO

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def cantus : Voice := ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 1, .note ⟨.C, 0, 4⟩ 1]⟩
def counterpoint : Voice := ⟨[.note ⟨.C, 0, 5⟩ 1, .note ⟨.B, -1, 4⟩ 1, .note ⟨.C, 0, 5⟩ 1]⟩

def certified : CertifiedScore (speciesRules .first) where
  cantus := cantus
  counterpoint := counterpoint
  valid := by decide +kernel

theorem withinRange : certified.counterpoint.events.all (fun e => match e with
    | .note p _ => decide (65 ≤ p.chromatic ∧ p.chromatic ≤ 72)
    | .rest _ => false) = true := by decide +kernel

def score : Score := certified.toScore
def scoreData : ScoreData := ScoreData.encode score
theorem recoverScore : scoreData.decode = .ok score := ScoreData.decode_encode score

end Musiclib.Synthesis
