import Syntax.Harmony.PartWriting
import Syntax.SATB

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

variable {α : Type}

def sound? (t u : Duration) : List TimedEvent → Option SpelledPitch
  | [] => none
  | e :: es => if e.start ≤ t ∧ u ≤ e.stop then e.pitch else sound? t u es

theorem sound_origin {t u : Duration} {es : List TimedEvent} {p : SpelledPitch}
    (h : sound? t u es = some p) : ∃ e ∈ es, e.start ≤ t ∧ u ≤ e.stop ∧ e.pitch = some p := by
  induction es with
  | nil => simp [sound?] at h
  | cons e es ih =>
    rw [sound?] at h
    split at h
    · rename_i he
      exact ⟨e, by simp, he.1, he.2, h⟩
    · obtain ⟨f, hf, hrest⟩ := ih h
      exact ⟨f, by simp [hf], hrest⟩

def readVoicing (s : Score) (t u : Duration) : Option Voicing := do
  let part := fun i ↦ sound? t u (Schenker.SATB.line s i)
  return ⟨← part 0, ← part 1, ← part 2, ← part 3⟩

structure Moment (α : Type) where
  start : Duration
  stop : Duration
  label : α
  notes : Voicing
  deriving DecidableEq

def scan (s : Score) (t : Duration) : List (Duration × α) → Option (List (Moment α))
  | [] => if s.voices.all (fun v ↦ decide (Voice.elapsed v.events = t)) then some [] else none
  | (d, a) :: rest => do
    guard (0 < d)
    let v ← readVoicing s t (t + d)
    let xs ← scan s (t + d) rest
    return ⟨t,t + d,a,v⟩ :: xs

def readScore (s : Score) (plan : List (Duration × α)) : Option (List (Moment α)) := do
  guard (s.voices.length = 4)
  guard (!plan.isEmpty)
  guard (s.voices.all fun v ↦ v.events.all fun e ↦ decide (0 < e.duration))
  scan s 0 plan

def adjacent (test : α → α → Bool) (xs : List α) : Bool :=
  (xs.zip xs.tail).all fun ab ↦ test ab.1 ab.2

def harmonicReading (r : Practice) (xs : List (Moment Analysis)) : Bool :=
  xs.all (fun x ↦ realization r x.label x.notes) &&
  adjacent (fun x y ↦ partWriting r x.label y.label x.notes y.notes) xs

def checks (r : Practice) (s : Score) (plan : List (Duration × Analysis)) : Bool :=
  (readScore s plan).any (harmonicReading r)

def endsWithCadence (form : Cadence) (xs : List (Moment Analysis)) : Bool :=
  match xs.reverse with
  | b :: a :: _ => cadence form a.label b.label b.notes.soprano
  | _ => false

def cadentialScore (r : Practice) (s : Score) (plan : List (Duration × Analysis))
    (form : Cadence) : Bool :=
  (readScore s plan).any (fun xs ↦ harmonicReading r xs && endsWithCadence form xs)

theorem checked_thirds {r : Practice} {s : Score} {plan : List (Duration × Analysis)}
    (h : checks r s plan = true) {xs : List (Moment Analysis)} (hx : readScore s plan = some xs)
    {x : Moment Analysis} (hm : x ∈ xs) {c : Chord}
    (hc : x.label.kind.tertian? x.label.key = some c) :
    ∃ p ∈ x.notes.pitches, spelling c.third = spelling p := by
  rw [checks, hx] at h
  change harmonicReading r xs = true at h
  exact third_is_present hc (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 x hm)

namespace Examples

def dominantSeventh : Analysis := ⟨cMajor,.primary .V7,.root⟩
def tonic : Analysis := ⟨cMajor,.natural 0 .triad,.root⟩
def authenticPlan : List (Duration × Analysis) := [(1,dominantSeventh),(1,tonic)]

def pair (p q : SpelledPitch) : Voice := ⟨[.note p 1, .note q 1]⟩

def authentic : Score := ⟨[
  pair ⟨.B,0,4⟩ ⟨.C,0,5⟩, pair ⟨.F,0,4⟩ ⟨.E,0,4⟩,
  pair ⟨.D,0,4⟩ ⟨.C,0,4⟩, pair ⟨.G,0,2⟩ ⟨.C,0,3⟩]⟩

def missingThird : Score := ⟨[
  pair ⟨.G,0,4⟩ ⟨.C,0,5⟩, pair ⟨.F,0,4⟩ ⟨.E,0,4⟩,
  pair ⟨.D,0,4⟩ ⟨.C,0,4⟩, pair ⟨.G,0,2⟩ ⟨.C,0,3⟩]⟩

def wrongLeading : Score := ⟨[
  pair ⟨.B,0,4⟩ ⟨.G,0,4⟩, pair ⟨.F,0,4⟩ ⟨.E,0,4⟩,
  pair ⟨.D,0,4⟩ ⟨.C,0,4⟩, pair ⟨.G,0,2⟩ ⟨.C,0,3⟩]⟩

def wrongSeventh : Score := ⟨[
  pair ⟨.B,0,4⟩ ⟨.C,0,5⟩, pair ⟨.F,0,4⟩ ⟨.G,0,4⟩,
  pair ⟨.D,0,4⟩ ⟨.E,0,4⟩, pair ⟨.G,0,2⟩ ⟨.C,0,3⟩]⟩

def parallels : Score := ⟨[
  pair ⟨.C,0,5⟩ ⟨.D,0,5⟩, pair ⟨.G,0,4⟩ ⟨.A,0,4⟩,
  pair ⟨.E,0,4⟩ ⟨.F,0,4⟩, pair ⟨.C,0,3⟩ ⟨.D,0,3⟩]⟩

def heldSoprano : Score := ⟨[
  ⟨[.note ⟨.C,0,5⟩ 2]⟩, pair ⟨.G,0,4⟩ ⟨.A,0,4⟩,
  pair ⟨.E,0,4⟩ ⟨.F,0,4⟩, pair ⟨.C,0,3⟩ ⟨.F,0,3⟩]⟩

def lateBass : Score := ⟨[
  pair ⟨.B,0,4⟩ ⟨.C,0,5⟩, pair ⟨.F,0,4⟩ ⟨.E,0,4⟩,
  pair ⟨.D,0,4⟩ ⟨.C,0,4⟩, ⟨[.rest 1, .note ⟨.C,0,3⟩ 1]⟩]⟩

set_option maxHeartbeats 800000 in
theorem accepts_perfect_authentic :
    cadentialScore chorale authentic authenticPlan .perfectAuthentic = true := by decide +kernel

theorem rejects_missing_third : checks chorale missingThird authenticPlan = false := by
  decide +kernel

theorem rejects_unresolved_leading : checks chorale wrongLeading authenticPlan = false := by
  decide +kernel

theorem rejects_upward_seventh : checks chorale wrongSeventh authenticPlan = false := by
  decide +kernel

theorem rejects_parallel_octaves : checks chorale parallels
    [(1,tonic),(1,⟨cMajor,.natural 1 .triad,.root⟩)] = false := by decide +kernel

theorem accepts_held_soprano : checks chorale heldSoprano
    [(1,tonic),(1,⟨cMajor,.natural 3 .triad,.root⟩)] = true := by decide +kernel

theorem rejects_late_bass : readScore lateBass authenticPlan = none := by decide +kernel

theorem rejects_omitted_ending : readScore authentic [(1,dominantSeventh)] = none := by
  decide +kernel

theorem rejects_omitted_fifth_when_required :
    checks { chorale with allowOmittedFifth := false } authentic authenticPlan = false := by
  decide +kernel

end Examples
end Musiclib.Syntax.Harmony
