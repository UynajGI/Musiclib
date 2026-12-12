import Math.Meter.Grid

namespace Musiclib.Meter
open Musiclib.Core

structure Span where
  index : ℕ
  start : Duration
  event : Event
  deriving DecidableEq

def Span.stop (e : Span) : Duration := e.start + e.event.duration

def Span.pitch (e : Span) : Option SpelledPitch :=
  match e.event with
  | .note p _ => some p
  | .rest _ => none

def scan (i : ℕ) (t : Duration) : List Event → List Span
  | [] => []
  | e :: es => ⟨i,t,e⟩ :: scan (i + 1) (t + e.duration) es

def spans (v : Voice) := scan 0 0 v.events

structure Fragment where
  source : ℕ
  start : Duration
  pitch : Option SpelledPitch
  length : Duration
  tieIn : Bool
  tieOut : Bool
  deriving DecidableEq

def splitAtLines (i : ℕ) (p : Option SpelledPitch) (a b : Duration) (held : Bool) :
    List Duration → List Fragment
  | [] => [⟨i,a,p,b-a,p.isSome && held,false⟩]
  | c :: cs =>
    if a < c ∧ c < b then
      ⟨i,a,p,c-a,p.isSome && held,p.isSome⟩ :: splitAtLines i p c b true cs
    else splitAtLines i p a b held cs

theorem split_end (i : ℕ) (p : Option SpelledPitch) (a b : Duration) (held : Bool)
    (cs : List Duration) (h : a ≤ b) :
    a + ((splitAtLines i p a b held cs).map Fragment.length).sum = b := by
  induction cs generalizing a held with
  | nil => simp [splitAtLines, add_tsub_cancel_of_le h]
  | cons c cs ih =>
    rw [splitAtLines]
    split
    next hc =>
      simp only [List.map_cons, List.sum_cons, ← add_assoc, add_tsub_cancel_of_le hc.1.le]
      exact ih c true hc.2.le
    next => exact ih a held h

def Span.split (e : Span) (lines : List Duration) : List Fragment :=
  splitAtLines e.index e.pitch e.start e.stop false lines

theorem Span.split_duration (e : Span) (lines : List Duration) :
    ((e.split lines).map Fragment.length).sum = e.event.duration := by
  have h : e.start ≤ e.stop := le_add_of_nonneg_right zero_le
  exact add_left_cancel (split_end e.index e.pitch e.start e.stop false lines h)

def Plan.splitVoice (plan : Plan) (v : Voice) : List Fragment :=
  (spans v).flatMap fun e ↦ e.split plan.barlines

theorem Plan.split_duration (plan : Plan) (v : Voice) :
    ((plan.splitVoice v).map Fragment.length).sum = Voice.elapsed v.events := by
  suffices h : ∀ (es : List Event) (i : ℕ) (t : Duration),
      (((scan i t es).flatMap fun e ↦ e.split plan.barlines).map Fragment.length).sum =
        Voice.elapsed es from h v.events 0 0
  intro es
  induction es with
  | nil => intro i t; simp [scan, Voice.elapsed]
  | cons e es ih =>
    intro i t
    simp only [scan, List.flatMap_cons, List.map_append, List.sum_append, Span.split_duration,
      ih, Voice.elapsed, List.map_cons, List.sum_cons]

structure Syncopation where
  voice : ℕ
  event : ℕ
  onset : Duration
  accent : Duration
  gain : ℕ
  deriving DecidableEq

abbrev Crosses (plan : Plan) (e : Span) (p : Pulse) :=
  e.pitch.isSome = true ∧ e.start < p.time ∧ p.time < e.stop ∧
    plan.strength e.start < p.strength

def Plan.syncopations (plan : Plan) (s : Score) : List Syncopation :=
  s.voices.zipIdx.flatMap fun v ↦ (spans v.1).flatMap fun e ↦
    plan.pulses.filterMap fun p ↦
      if Crosses plan e p then
        some ⟨v.2, e.index, e.start, p.time, p.strength - plan.strength e.start⟩
      else none

theorem release_excluded (plan : Plan) (e : Span) (p : Pulse) (h : e.stop ≤ p.time) :
    ¬ Crosses plan e p := fun hc ↦ (not_lt_of_ge h) hc.2.2.1

private def c4 : SpelledPitch := ⟨.C,0,4⟩
private def bars : Plan := ⟨[full common, full triple, full triple]⟩
private def sustained : Voice := ⟨[.rest 3, .note c4 5, .rest 2]⟩

set_option maxRecDepth 4096 in
theorem ties_and_releases : bars.Fits ⟨[sustained]⟩ ∧
    bars.splitVoice sustained =
      [⟨0,0,none,3,false,false⟩, ⟨1,3,some c4,1,false,true⟩, ⟨1,4,some c4,3,true,true⟩,
       ⟨1,7,some c4,1,true,false⟩, ⟨2,8,none,2,false,false⟩] ∧
    bars.syncopations ⟨[sustained]⟩ = [⟨0,1,3,4,2⟩, ⟨0,1,3,7,2⟩] ∧
    bars.syncopations ⟨[⟨[.rest 3, .note c4 1, .note c4 6]⟩]⟩ = [] ∧
    bars.splitVoice ⟨[.rest 7]⟩ = [⟨0,0,none,4,false,false⟩, ⟨0,4,none,3,false,false⟩] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

abbrev Sonority := List ℤ

def sounding (es : List Span) (t : Duration) (before : Bool) : Sonority :=
  let classes := es.filterMap fun e ↦ do
    let p ← e.pitch
    let active := if before then decide (e.start < t ∧ t ≤ e.stop)
      else decide (e.start ≤ t ∧ t < e.stop)
    if active then some (p.chromatic % 12) else none
  classes.eraseDups.mergeSort

def boundaries (s : Score) : List Duration :=
  let es := s.voices.flatMap spans
  let times := (es.flatMap fun e ↦ [e.start, e.stop]).eraseDups.mergeSort
  times.filter fun t ↦ sounding es t true != sounding es t false

structure Harmony where
  onset : Duration
  length : Duration
  classes : Sonority
  deriving DecidableEq

def harmonicRhythm (s : Score) : List Harmony :=
  let ts := boundaries s
  (ts.zip ts.tail).map fun ab ↦ ⟨ab.1, ab.2 - ab.1, sounding (s.voices.flatMap spans) ab.1 false⟩

private def progression : Score :=
  ⟨[⟨[.note ⟨.C,0,3⟩ 1, .note ⟨.E,0,3⟩ 1, .note ⟨.F,0,3⟩ 2]⟩,
    ⟨[.note ⟨.E,0,4⟩ 1, .note c4 3]⟩,
    ⟨[.note ⟨.G,0,4⟩ 2, .note ⟨.A,0,4⟩ 2]⟩]⟩

set_option maxRecDepth 4096 in
theorem inversions_merge : harmonicRhythm progression =
    [⟨0,2,[0,4,7]⟩, ⟨2,2,[0,5,9]⟩] ∧ 1 ∉ boundaries progression ∧
    harmonicRhythm ⟨[⟨[.note c4 1, .rest 1, .note c4 1]⟩]⟩ =
      [⟨0,1,[0]⟩, ⟨1,1,[]⟩, ⟨2,1,[0]⟩] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Meter
