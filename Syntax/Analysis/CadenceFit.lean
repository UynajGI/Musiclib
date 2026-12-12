import Syntax.Analysis.Continuity
import Math.Expectation.Integration

namespace Musiclib.Syntax.Analysis.CadenceFit
open Musiclib.Cognition Musiclib.Expectation Musiclib.Expectation.Fit
open Musiclib.Syntax.Schenker.SATB.R278

def home : TPS.State := ⟨4,0⟩
def dominant : TPS.State := ⟨4,1⟩
def training : Trial := ⟨home,(f2.part 0).pitch.pitchClass,[home,dominant],dominant⟩
def test : Trial := ⟨dominant,(f5.part 0).pitch.pitchClass,[home,dominant],home⟩

set_option maxHeartbeats 1000000 in
theorem held_out :
    (f0.part 0).pitch.pitchClass ∈ TPS.layer home 2 ∧ TPS.delta home dominant = 5 ∧
    best [training] [4,6] = [6] ∧ errorCount [test] 6 = 0 ∧ errorCount [test] 4 = 1 := by
  decide +kernel

def firstChoice : Fin test.options.length := ⟨0,by decide +kernel⟩

theorem closing_mode (t : Ensemble.Temperature) :
    ∀ j, ((model test 6).law t ⟨firstChoice,trivial⟩).prob j ≤
      ((model test 6).law t ⟨firstChoice,trivial⟩).prob firstChoice := by
  apply (modal 6 (x := test) firstChoice t).mpr
  decide +kernel

end Musiclib.Syntax.Analysis.CadenceFit
