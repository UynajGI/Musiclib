import Syntax.Species

/-! # Pure validation and certification of a pair of voices -/

namespace Musiclib.Validation
open Musiclib.Core Musiclib.Syntax

structure Report where
  findings : List Violation

def inspect (rules : CounterpointRuleSet) (cf cp : Voice) : Report := ⟨rules.inspect cf cp⟩

def Report.accepted (r : Report) : Bool := r.findings.all fun v => v.severity != .hard

def Report.softPenalty (r : Report) : Nat := penalty r.findings

theorem accepted_iff (rules : CounterpointRuleSet) (cf cp : Voice) :
    (inspect rules cf cp).accepted = true ↔ ValidCounterpoint rules cf cp := Iff.rfl

def certify (rules : CounterpointRuleSet) (cf cp : Voice) : Option (CertifiedScore rules) :=
  if h : ValidCounterpoint rules cf cp then some ⟨cf, cp, h⟩ else none

theorem certify_iff (rules : CounterpointRuleSet) (cf cp : Voice) :
    (certify rules cf cp).isSome = true ↔ ValidCounterpoint rules cf cp := by
  by_cases h : ValidCounterpoint rules cf cp <;> simp [certify, h]

end Musiclib.Validation
