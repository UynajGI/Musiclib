import Services.Synthesis.FiniteTable

/-! # A phrase-sensitive search containing several families, rejected rows and a positive optimum -/

namespace Musiclib.Synthesis.FiniteExample
open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint Musiclib.Syntax.FiniteSynthesis

private def cf : Voice := ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.D,0,4⟩ 1, .note ⟨.C,0,4⟩ 1]⟩
private def topC := Event.note ⟨.C,0,5⟩ 1
private def flatB := Event.note ⟨.B,-1,4⟩ 1
private def lowF := Event.note ⟨.F,0,4⟩ 1
private def highC := Event.note ⟨.C,0,6⟩ 1

private def families : List Family := [
  ⟨"single phrase", [[[topC], [flatB], [topC]]]⟩,
  ⟨"two phrases", [[[topC]], [[flatB, lowF, highC], [topC]]]⟩,
  ⟨"subdivided middle", [[[topC]], [[.note ⟨.B,-1,4⟩ (NNRat.divNat 1 2)],
    [.note ⟨.A,0,4⟩ (NNRat.divNat 1 2)], [topC]]]⟩]

private def phrased : Rule := .hard "opening and continuation" (fun _ c => c.sections.length = 2)
  (fun _ _ => inferInstance)

private def exposure : Rule := .soft "top C exposure" (NNRat.divNat 1 4)
  (fun _ c => (c.voice.events.filter (· == topC)).length)

private def lowerRegister : Rule := .soft "low F color" (NNRat.divNat 3 2)
  (fun _ c => (c.voice.events.filter (· == lowF)).length)

def problem : Problem := ⟨cf, 65, 72, families, legacyRules (speciesRules .first) ++ [phrased, exposure, lowerRegister]⟩

def impossible : Problem := { problem with rules := problem.rules ++ [
  .hard "three phrases" (fun _ c => c.sections.length = 3) (fun _ _ => inferInstance)] }

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

example : problem.verify 1 (NNRat.divNat 1 2) = true := by decide +kernel
example : problem.verify 0 (NNRat.divNat 1 2) = false := by decide +kernel
example : problem.verify 1 0 = false := by decide +kernel
example : problem.verify 2 2 = false := by decide +kernel
example : problem.verify 3 (NNRat.divNat 1 2) = false := by decide +kernel
example : ∀ c ∈ impossible.domain, ¬ impossible.Feasible c := by decide +kernel

end Musiclib.Synthesis.FiniteExample
