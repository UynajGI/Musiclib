import Services.Validation.Check

/-! # Kernel regression cases for rhythmic alignment, suspensions and certification -/

namespace Musiclib.Validation.Examples
open Musiclib.Core Musiclib.Syntax Musiclib.Syntax.Counterpoint

private def c4 : SpelledPitch := ⟨.C,0,4⟩
private def d4 : SpelledPitch := ⟨.D,0,4⟩
private def g3 : SpelledPitch := ⟨.G,0,3⟩
private def g4 : SpelledPitch := ⟨.G,0,4⟩
private def c5 : SpelledPitch := ⟨.C,0,5⟩
private def twoBars : Voice := ⟨[.note c4 4, .note c4 4]⟩

example : ValidCounterpoint (speciesRules .first) twoBars ⟨[.note g4 4,.note c5 4]⟩ := by decide +kernel
example : ValidCounterpoint (speciesRules .second) twoBars ⟨[.rest 2,.note g4 2,.note c5 4]⟩ := by decide +kernel
example : ValidCounterpoint (speciesRules .third) twoBars
    ⟨[.note c5 1,.note ⟨.D,0,5⟩ 1,.note ⟨.E,0,5⟩ 1,.note g4 1,.note c5 4]⟩ := by decide +kernel

private def suspensionCantus : Voice := ⟨[.note g3 2,.note d4 2,.note g3 2]⟩
private def suspension : Voice := ⟨[.rest 1,.note g4 2,.note ⟨.F,1,4⟩ 1,.note g4 2]⟩

example : ValidCounterpoint (speciesRules .fourth) suspensionCantus suspension := by decide +kernel
example : ValidCounterpoint (speciesRules .fifth) suspensionCantus suspension := by decide +kernel
example : ¬ ValidCounterpoint (speciesRules .fourth) suspensionCantus
    ⟨[.rest 1,.note g4 1,.note g4 1,.note ⟨.F,1,4⟩ 1,.note g4 2]⟩ := by decide +kernel

private def parallelFifths := inspect palestrina ⟨[.note c4 1,.note d4 1]⟩
  ⟨[.note g4 1,.note ⟨.A,0,4⟩ 1]⟩
example : parallelFifths.findings.map (fun v => (v.rule,v.time,v.cfIndex,v.cpIndex)) =
    [("parallel-perfect",1,some 1,some 1)] := by decide +kernel

example : (inspect chorale ⟨[.note c4 1,.note d4 1]⟩ ⟨[.note g4 1,.note ⟨.A,0,4⟩ 1]⟩).softPenalty = 3 := by decide +kernel
example : ¬ ValidCounterpoint chorale ⟨[.rest 0,.note c4 1]⟩ ⟨[.note g4 2]⟩ := by decide +kernel

end Musiclib.Validation.Examples
