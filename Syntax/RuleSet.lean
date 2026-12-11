import Core.Time

/-! # Counterpoint judgments on a shared, rational time line -/

namespace Musiclib.Syntax
open Musiclib.Core

structure TimedEvent where
  index : Nat
  start : TimePoint
  event : Event
  deriving DecidableEq

def TimedEvent.stop (e : TimedEvent) := e.start + e.event.duration

def TimedEvent.pitch (e : TimedEvent) : Option SpelledPitch :=
  match e.event with
  | .note p _ => some p
  | .rest _ => none

def timeline (v : Voice) : List TimedEvent :=
  let rec scan (i : Nat) (t : TimePoint) : List Event → List TimedEvent
    | [] => []
    | e :: es => ⟨i,t,e⟩ :: scan (i+1) (t+e.duration) es
  scan 0 0 v.events

structure Slice where
  cf : TimedEvent
  cp : TimedEvent
  start : TimePoint
  stop : TimePoint
  deriving DecidableEq

/-- Sweep the sorted half-open intervals. Simultaneous endings advance both voices. -/
def align : List TimedEvent → List TimedEvent → List Slice
  | [], _ | _, [] => []
  | a :: as, b :: bs =>
    let left := max a.start b.start
    let right := min a.stop b.stop
    let next := if a.stop < b.stop then align as (b :: bs)
      else if b.stop < a.stop then align (a :: as) bs else align as bs
    if left < right then ⟨a,b,left,right⟩ :: next else next
termination_by xs ys => xs.length + ys.length

structure Finding where
  time : TimePoint
  cfIndex : Option Nat
  cpIndex : Option Nat
  deriving DecidableEq

def Slice.location (s : Slice) : Finding := ⟨s.start,s.cf.index,s.cp.index⟩

structure CounterpointInput where
  cantus : List TimedEvent
  counterpoint : List TimedEvent
  slices : List Slice

def CounterpointInput.ofVoices (cf cp : Voice) : CounterpointInput :=
  let a := timeline cf
  let b := timeline cp
  ⟨a,b,align a b⟩

inductive Severity where
  | hard
  | soft (weight : Nat)
  deriving DecidableEq, Repr

structure CounterpointRule where
  name : String
  severity : Severity
  violations : CounterpointInput → List Finding

structure CounterpointRuleSet where
  rules : List CounterpointRule

structure Violation extends Finding where
  rule : String
  severity : Severity
  deriving DecidableEq

def CounterpointRuleSet.inspect (rules : CounterpointRuleSet) (cf cp : Voice) : List Violation :=
  let input := CounterpointInput.ofVoices cf cp
  rules.rules.flatMap fun rule =>
    (rule.violations input).map fun f => ⟨f, rule.name, rule.severity⟩

def ValidCounterpoint (rules : CounterpointRuleSet) (cf cp : Voice) : Prop :=
  (rules.inspect cf cp).all (fun v => v.severity != .hard) = true

instance (rules : CounterpointRuleSet) (cf cp : Voice) : Decidable (ValidCounterpoint rules cf cp) :=
  inferInstanceAs (Decidable (_ = true))

def penalty (findings : List Violation) : Nat :=
  (findings.map fun v => match v.severity with | .hard => 0 | .soft w => w).sum

structure CertifiedScore (rules : CounterpointRuleSet) where
  cantus : Voice
  counterpoint : Voice
  valid : ValidCounterpoint rules cantus counterpoint

def CertifiedScore.toScore {rules : CounterpointRuleSet} (s : CertifiedScore rules) : Score :=
  ⟨[s.cantus, s.counterpoint]⟩

end Musiclib.Syntax
