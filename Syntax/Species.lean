import Syntax.Counterpoint.Windows

/-! # Two-part counterpoint profiles

The species exercises use an isochronous cantus, one cantus note per bar. The second
voice may be above or below it. Fourth species uses an opening half rest and a single
sustained event across each tied bar line. The florid profile permits mixtures on the
quarter-bar grid. The separate corpus profiles accept freely timed cantus lines.
-/

namespace Musiclib.Syntax.Counterpoint
open Musiclib.Core

inductive Species where
  | first | second | third | fourth | fifth
  deriving DecidableEq, Repr

private def selected (xs : List Slice) (test : Slice → Bool) :=
  (xs.filter test).map Slice.location

def contextChecks (xs : List Slice) (test : Window.Test) : List Finding :=
  let rec go (prev : Option Slice) : List Slice → List Finding
    | [] => []
    | s :: ss =>
      let rest := go (some s) ss
      if test prev s ss.head? then s.location :: rest else rest
  go none xs

theorem contextChecks_eq (xs : List Slice) (test : Window.Test) :
    contextChecks xs test = (Window.faults xs test).map (fun w ↦ w.center.location) := by
  suffices ∀ p, contextChecks.go test p xs =
      ((Window.scan p xs).filter fun w ↦ test w.previous w.center w.following).map
        (fun w ↦ w.center.location) from this none
  induction xs with
  | nil => intro p; rfl
  | cons x xs ih =>
    intro p
    simp only [contextChecks.go, Window.scan, List.filter_cons, ih]
    split <;> rfl

theorem contextChecks_iff (xs : List Slice) (test : Window.Test) :
    contextChecks xs test = [] ↔
    ∀ l c r, xs = l ++ c :: r → test l.getLast? c r.head? = false := by
  rw [contextChecks_eq, List.map_eq_nil_iff, Window.no_faults]

private def pitches (s : Slice) : Option (SpelledPitch × SpelledPitch) := do
  return (← s.cf.pitch, ← s.cp.pitch)

/-- Classify a written harmonic interval from its registrally lower endpoint. -/
private def quality (a b : SpelledPitch) : Nat × Nat :=
  let i := if a.chromatic ≤ b.chromatic then Interval.between a b else Interval.between b a
  ((i.diatonic % 7).toNat, (i.chromatic % 12).toNat)

private def perfect (a b : SpelledPitch) := [(0,0),(4,7)].contains (quality a b)

private def consonant (a b : SpelledPitch) :=
  [(0,0),(2,3),(2,4),(4,7),(5,8),(5,9)].contains (quality a b)

private def step (a b : SpelledPitch) : Bool :=
  let i := Interval.between a b
  i.diatonic.natAbs == 1 && (i.chromatic.natAbs == 1 || i.chromatic.natAbs == 2) &&
    i.diatonic.sign == i.chromatic.sign

private def motion (a b : SpelledPitch) := (b.chromatic - a.chromatic).sign

private def parallels (x : CounterpointInput) := contextChecks x.slices fun previous s _ => Id.run do
  let some prev := previous | return false
  let some (a,b) := pitches prev | return false
  let some (c,d) := pitches s | return false
  return perfect a b && quality a b == quality c d && motion a c != 0 && motion a c == motion b d

private def leaps (x : CounterpointInput) := contextChecks x.slices fun previous s _ => Id.run do
  let some prev := previous | return false
  let some a := prev.cp.pitch | return false
  let some b := s.cp.pitch | return false
  return (b.chromatic - a.chromatic).natAbs > 7

private def durationErrors (x : CounterpointInput) : List Finding := Id.run do
  let a := x.cantus.getLast?
  let b := x.counterpoint.getLast?
  let ta := (a.map TimedEvent.stop).getD 0
  let tb := (b.map TimedEvent.stop).getD 0
  let zeroA := (x.cantus.filter (fun e => e.event.duration == 0)).map fun e => ⟨e.start,some e.index,none⟩
  let zeroB := (x.counterpoint.filter (fun e => e.event.duration == 0)).map fun e => ⟨e.start,none,some e.index⟩
  let ends := if ta != tb || ta == 0 then [⟨min ta tb,a.map TimedEvent.index,b.map TimedEvent.index⟩] else []
  return zeroA ++ zeroB ++ ends

private def cantusErrors (x : CounterpointInput) : List Finding :=
  match x.cantus with
  | [] => []
  | bar :: _ => (x.cantus.filter fun e => e.pitch.isNone || e.event.duration != bar.event.duration).map
      fun e => ⟨e.start,some e.index,none⟩

private def silent (s : Slice) := s.cp.pitch.isNone

private def rhythmErrors (kind : Species) (x : CounterpointInput) : List Finding := Id.run do
  let mut errors := []
  for bar in x.cantus do
    let group := x.slices.filter fun s => s.cf.index == bar.index
    let lastBar := bar.index + 1 == x.cantus.length
    let regular (parts : Nat) := group.length == parts && group.all fun s =>
      (!silent s || (parts > 1 && bar.index == 0 && s.start == 0)) &&
        s.start == s.cp.start && s.stop == s.cp.stop &&
        NNRat.divNat parts 1 * s.cp.event.duration == bar.event.duration
    let tiedBar := match group with
      | [a,b] => a.stop - a.start == b.stop - b.start && b.cp.start == b.start && !silent b &&
          (if bar.index == 0 then silent a else a.cp.start < bar.start && !silent a) &&
          (b.cp.stop > bar.stop || (bar.index + 2 == x.cantus.length && b.cp.stop == bar.stop))
      | _ => false
    let florid := !group.isEmpty && group.all fun s =>
      let offset := s.start - bar.start
      (!silent s || (bar.index == 0 && s.start == 0)) &&
        ([0,1,2,3] : List Nat).any fun j => 4 * offset == NNRat.divNat j 1 * bar.event.duration
    let fullFinal := match group with
      | [s] => !silent s && s.cp.stop == bar.stop &&
          (s.cp.start == bar.start || ((kind == .fourth || kind == .fifth) && s.cp.start < bar.start))
      | _ => false
    let valid := if lastBar then fullFinal else match kind with
      | .first => regular 1
      | .second => regular 2
      | .third => regular 4
      | .fourth => tiedBar
      | .fifth => florid
    if !valid then errors := ⟨bar.start,some bar.index,group.head?.map (fun s => s.cp.index)⟩ :: errors
  return errors.reverse

private def dissonances (kind : Species) (x : CounterpointInput) :=
  contextChecks x.slices fun previous s following => Id.run do
    let some (a,b) := pitches s | return false
    if consonant a b then return false
    let some prev := previous | return true
    let some next := following | return true
    let some (lcf,lcp) := pitches prev | return true
    let some (rcf,rcp) := pitches next | return true
    let weak := s.start > s.cf.start
    let weakStep := weak && s.cp.start == s.start && consonant lcf lcp && consonant rcf rcp &&
      step lcp b && step b rcp
    let passing := weakStep && motion lcp b == motion b rcp
    let neighbor := weakStep && rcp == lcp
    let prepared := prev.cp.index == s.cp.index && s.start == s.cf.start && next.cf.index == s.cf.index &&
      consonant lcf lcp && consonant rcf rcp && step b rcp && motion b rcp == -1
    return !(match kind with
      | .first => false
      | .second => passing
      | .third => passing || neighbor
      | .fourth => prepared
      | .fifth => passing || neighbor || prepared)

private def endpoints (x : CounterpointInput) : List Finding :=
  let sounding := x.slices.filter fun s => (pitches s).isSome
  let opening := selected sounding.head?.toList fun s => match pitches s with
    | some (a,b) => !perfect a b
    | none => false
  let closing := selected sounding.getLast?.toList fun s => match pitches s with
    | some (a,b) => quality a b != (0,0)
    | none => false
  (opening ++ closing).eraseDups

private def crossing (x : CounterpointInput) := selected x.slices fun s => match pitches s with
  | some (a,b) => a.chromatic > b.chromatic
  | none => false

def speciesRules (kind : Species) : CounterpointRuleSet := ⟨[
  ⟨"positive-equal-duration",.hard,durationErrors⟩,
  ⟨"cantus-bars",.hard,cantusErrors⟩,
  ⟨"species-rhythm",.hard,rhythmErrors kind⟩,
  ⟨"perfect-endpoints",.hard,endpoints⟩,
  ⟨"parallel-perfect",.hard,parallels⟩,
  ⟨"dissonance-treatment",.hard,dissonances kind⟩,
  ⟨"upper-leap-over-fifth",.soft 1,leaps⟩]⟩

/-- A freely timed two-voice profile with passing, neighboring and prepared dissonance. -/
def palestrina : CounterpointRuleSet := ⟨[
  ⟨"positive-equal-duration",.hard,durationErrors⟩,
  ⟨"parallel-perfect",.hard,parallels⟩,
  ⟨"dissonance-treatment",.soft 2,dissonances .fifth⟩,
  ⟨"upper-leap-over-fifth",.soft 1,leaps⟩]⟩

/-- Corpus pairs are ordered as the notated lower voice followed by the upper voice. -/
def chorale : CounterpointRuleSet := ⟨[
  ⟨"positive-equal-duration",.hard,durationErrors⟩,
  ⟨"parallel-perfect",.soft 3,parallels⟩,
  ⟨"voice-crossing",.soft 1,crossing⟩,
  ⟨"upper-leap-over-fifth",.soft 1,leaps⟩]⟩

end Musiclib.Syntax.Counterpoint
