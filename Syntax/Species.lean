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

def Species.selected (xs : List Slice) (test : Slice → Bool) :=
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

namespace Species

def pitches (s : Slice) : Option (SpelledPitch × SpelledPitch) := do
  return (← s.cf.pitch, ← s.cp.pitch)

/-- Classify a written harmonic interval from its registrally lower endpoint. -/
def quality (a b : SpelledPitch) : Nat × Nat :=
  let i := if a.chromatic ≤ b.chromatic then Interval.between a b else Interval.between b a
  ((i.diatonic % 7).toNat, (i.chromatic % 12).toNat)

def perfect (a b : SpelledPitch) := [(0,0),(4,7)].contains (quality a b)

def consonant (a b : SpelledPitch) :=
  [(0,0),(2,3),(2,4),(4,7),(5,8),(5,9)].contains (quality a b)

def step (a b : SpelledPitch) : Bool :=
  let i := Interval.between a b
  i.diatonic.natAbs == 1 && (i.chromatic.natAbs == 1 || i.chromatic.natAbs == 2) &&
    i.diatonic.sign == i.chromatic.sign

def motion (a b : SpelledPitch) := (b.chromatic - a.chromatic).sign

def parallelTest (p : Option Slice) (s : Slice) (_ : Option Slice) :=
  match p.bind pitches, pitches s with
  | some (a, b), some (c, d) =>
    perfect a b && quality a b == quality c d && motion a c != 0 && motion a c == motion b d
  | _, _ => false

def leapTest (p : Option Slice) (s : Slice) (_ : Option Slice) :=
  match p.bind (fun l ↦ l.cp.pitch), s.cp.pitch with
  | some a, some b => decide ((b.chromatic - a.chromatic).natAbs > 7)
  | _, _ => false

def parallels (x : CounterpointInput) := contextChecks x.slices parallelTest

def leaps (x : CounterpointInput) := contextChecks x.slices leapTest

def finish (es : List TimedEvent) := (es.getLast?.map TimedEvent.stop).getD 0

def durationErrors (x : CounterpointInput) : List Finding :=
  let ta := finish x.cantus
  let tb := finish x.counterpoint
  let zeroA := (x.cantus.filter (fun e ↦ e.event.duration == 0)).map fun e ↦
    Finding.mk e.start (some e.index) none
  let zeroB := (x.counterpoint.filter (fun e ↦ e.event.duration == 0)).map fun e ↦
    Finding.mk e.start none (some e.index)
  let ends := if ta != tb || ta == 0 then
    [Finding.mk (min ta tb) (x.cantus.getLast?.map TimedEvent.index)
      (x.counterpoint.getLast?.map TimedEvent.index)] else []
  zeroA ++ zeroB ++ ends

def cantusErrors (x : CounterpointInput) : List Finding :=
  match x.cantus with
  | [] => []
  | bar :: _ =>
    (x.cantus.filter fun e ↦ e.pitch.isNone || e.event.duration != bar.event.duration).map
      fun e ↦ ⟨e.start, some e.index, none⟩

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
  simp [Regular, regular, and_assoc, Option.isSome_iff_ne_none]

theorem tied_iff (n : ℕ) (bar : TimedEvent) (g : List Slice) :
    tiedBar n bar g = true ↔ Tied n bar g := by
  match g with
  | [] | [_] | _ :: _ :: _ :: _ => simp [tiedBar, Tied]
  | [a, b] =>
    by_cases h : bar.index = 0 <;> simp [tiedBar, Tied, h, and_assoc, Option.isSome_iff_ne_none]

theorem florid_iff (bar : TimedEvent) (g : List Slice) :
    florid bar g = true ↔ Florid bar g := by
  simp [florid, Florid, Option.isSome_iff_ne_none]

theorem final_iff (k : Species) (bar : TimedEvent) (g : List Slice) :
    fullFinal k bar g = true ↔ Final k bar g := by
  match g with
  | [] | _ :: _ :: _ => simp [fullFinal, Final]
  | [_] => simp [fullFinal, Final, and_assoc, Option.isSome_iff_ne_none]

theorem bar_iff (k : Species) (n : ℕ) (bar : TimedEvent) (g : List Slice) :
    barCheck k n bar g = true ↔ Rhythm k n bar g := by
  by_cases h : bar.index + 1 = n
  · simpa [barCheck, Rhythm, h] using final_iff k bar g
  cases k <;> simp [barCheck, Rhythm, h, regular_iff, tied_iff, florid_iff]

theorem rhythm_iff (k : Species) (x : CounterpointInput) : rhythmErrors k x = [] ↔
    ∀ bar ∈ x.cantus, Rhythm k x.cantus.length bar (group x bar) := by
  simp [rhythmErrors, bar_iff]

def treatment (k : Species) (l s r : Slice) (a b c d e : SpelledPitch) : Bool :=
  let weakStep := s.start > s.cf.start && s.cp.start == s.start &&
    consonant a b && consonant d e && step b c && step c e
  let passing := weakStep && motion b c == motion c e
  let neighbor := weakStep && e == b
  let prepared := l.cp.index == s.cp.index && s.start == s.cf.start && r.cf.index == s.cf.index &&
    consonant a b && consonant d e && step c e && motion c e == -1
  match k with
  | .first => false
  | .second => passing
  | .third => passing || neighbor
  | .fourth => prepared
  | .fifth => passing || neighbor || prepared

def exceptionTest (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice)
    (c : SpelledPitch) :=
  match p, n with
  | some l, some r => match pitches l, pitches r with
    | some (a, b), some (d, e) => treatment k l s r a b c d e
    | _, _ => false
  | _, _ => false

def dissonanceTest (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice) :=
  match pitches s with
  | none => false
  | some (a, b) => !(consonant a b || exceptionTest k p s n b)

def dissonances (k : Species) (x : CounterpointInput) :=
  contextChecks x.slices (dissonanceTest k)

def sounding (x : CounterpointInput) := x.slices.filter fun s ↦ (pitches s).isSome

def badOpening (s : Slice) := match pitches s with
  | some (a,b) => !perfect a b
  | none => false

def badClosing (s : Slice) := match pitches s with
  | some (a,b) => quality a b != (0,0)
  | none => false

def endpoints (x : CounterpointInput) : List Finding :=
  (selected (sounding x).head?.toList badOpening ++
    selected (sounding x).getLast?.toList badClosing).eraseDups

end Species

open Species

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
