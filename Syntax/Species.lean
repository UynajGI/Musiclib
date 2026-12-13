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

namespace Species

def group (x : CounterpointInput) (bar : TimedEvent) :=
  x.slices.filter fun s ↦ s.cf.index == bar.index

def regular (parts : ℕ) (bar : TimedEvent) (g : List Slice) :=
  g.length == parts && g.all fun s ↦
    (!s.cp.pitch.isNone || (parts > 1 && bar.index == 0 && s.start == 0)) &&
    s.start == s.cp.start && s.stop == s.cp.stop &&
    NNRat.divNat parts 1 * s.cp.event.duration == bar.event.duration

def tiedBar (n : ℕ) (bar : TimedEvent) : List Slice → Bool
  | [a, b] => a.stop - a.start == b.stop - b.start && b.cp.start == b.start &&
    !b.cp.pitch.isNone &&
    (if bar.index == 0 then a.cp.pitch.isNone else a.cp.start < bar.start && !a.cp.pitch.isNone) &&
    (b.cp.stop > bar.stop || (bar.index + 2 == n && b.cp.stop == bar.stop))
  | _ => false

def florid (bar : TimedEvent) (g : List Slice) :=
  !g.isEmpty && g.all fun s ↦
    (!s.cp.pitch.isNone || (bar.index == 0 && s.start == 0)) &&
    ([0, 1, 2, 3] : List ℕ).any fun j ↦
      4 * (s.start - bar.start) == NNRat.divNat j 1 * bar.event.duration

def fullFinal (k : Species) (bar : TimedEvent) : List Slice → Bool
  | [s] => !s.cp.pitch.isNone && s.cp.stop == bar.stop &&
    (s.cp.start == bar.start || ((k == .fourth || k == .fifth) && s.cp.start < bar.start))
  | _ => false

def barCheck (k : Species) (n : ℕ) (bar : TimedEvent) (g : List Slice) :=
  if bar.index + 1 == n then fullFinal k bar g else match k with
    | .first => regular 1 bar g
    | .second => regular 2 bar g
    | .third => regular 4 bar g
    | .fourth => tiedBar n bar g
    | .fifth => florid bar g

def rhythmErrors (k : Species) (x : CounterpointInput) : List Finding :=
  x.cantus.filterMap fun bar ↦
    let g := group x bar
    if barCheck k x.cantus.length bar g then none
    else some ⟨bar.start, some bar.index, g.head?.map fun s ↦ s.cp.index⟩

abbrev Regular (parts : ℕ) (bar : TimedEvent) (g : List Slice) :=
  g.length = parts ∧ ∀ s ∈ g,
    (s.cp.pitch ≠ none ∨ 1 < parts ∧ bar.index = 0 ∧ s.start = 0) ∧
    s.start = s.cp.start ∧ s.stop = s.cp.stop ∧
    NNRat.divNat parts 1 * s.cp.event.duration = bar.event.duration

abbrev Tied (n : ℕ) (bar : TimedEvent) (g : List Slice) :=
  ∃ a b : Slice, g = [a, b] ∧ a.stop - a.start = b.stop - b.start ∧
    b.cp.start = b.start ∧ b.cp.pitch ≠ none ∧
    (if bar.index = 0 then a.cp.pitch = none else a.cp.start < bar.start ∧ a.cp.pitch ≠ none) ∧
    (bar.stop < b.cp.stop ∨ bar.index + 2 = n ∧ b.cp.stop = bar.stop)

abbrev Florid (bar : TimedEvent) (g : List Slice) :=
  g ≠ [] ∧ ∀ s ∈ g, (s.cp.pitch ≠ none ∨ bar.index = 0 ∧ s.start = 0) ∧
    ∃ j ∈ ([0, 1, 2, 3] : List ℕ),
      4 * (s.start - bar.start) = NNRat.divNat j 1 * bar.event.duration

abbrev Final (k : Species) (bar : TimedEvent) (g : List Slice) :=
  ∃ s : Slice, g = [s] ∧ s.cp.pitch ≠ none ∧ s.cp.stop = bar.stop ∧
    (s.cp.start = bar.start ∨ (k = .fourth ∨ k = .fifth) ∧ s.cp.start < bar.start)

def Rhythm (k : Species) (n : ℕ) (bar : TimedEvent) (g : List Slice) : Prop :=
  if bar.index + 1 = n then Final k bar g else match k with
    | .first => Regular 1 bar g
    | .second => Regular 2 bar g
    | .third => Regular 4 bar g
    | .fourth => Tied n bar g
    | .fifth => Florid bar g

theorem regular_iff (parts : ℕ) (bar : TimedEvent) (g : List Slice) :
    regular parts bar g = true ↔ Regular parts bar g := by
  simp [Regular, regular, and_assoc]

theorem tied_iff (n : ℕ) (bar : TimedEvent) (g : List Slice) :
    tiedBar n bar g = true ↔ Tied n bar g := by
  match g with
  | [] | [_] | _ :: _ :: _ :: _ => simp [tiedBar, Tied]
  | [a, b] => by_cases h : bar.index = 0 <;> simp [tiedBar, Tied, h, and_assoc]

theorem florid_iff (bar : TimedEvent) (g : List Slice) :
    florid bar g = true ↔ Florid bar g := by
  simp [florid, Florid]

theorem final_iff (k : Species) (bar : TimedEvent) (g : List Slice) :
    fullFinal k bar g = true ↔ Final k bar g := by
  match g with
  | [] | [_] | _ :: _ :: _ => simp [fullFinal, Final, and_assoc]

theorem bar_iff (k : Species) (n : ℕ) (bar : TimedEvent) (g : List Slice) :
    barCheck k n bar g = true ↔ Rhythm k n bar g := by
  by_cases h : bar.index + 1 = n
  · simpa [barCheck, Rhythm, h] using final_iff k bar g
  cases k <;> simp [barCheck, Rhythm, h, regular_iff, tied_iff, florid_iff]

theorem rhythm_iff (k : Species) (x : CounterpointInput) : rhythmErrors k x = [] ↔
    ∀ bar ∈ x.cantus, Rhythm k x.cantus.length bar (group x bar) := by
  simp [rhythmErrors, bar_iff]

end Species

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
  ⟨"species-rhythm",.hard,Species.rhythmErrors kind⟩,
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
