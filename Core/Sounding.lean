import Core.AlgebraicScore
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold

namespace Musiclib.Core.Sounding
open Algebraic.Score (padTo elapsed_padTo splice length_splice)
open Algebraic.Trackwise

structure Note where
  onset : Duration
  length : Duration
  pitch : SpelledPitch
  deriving DecidableEq

def events (t : Duration) : List Event → Multiset Note
  | [] => 0
  | .rest d :: es => events (t + d) es
  | .note p d :: es => {⟨t, d, p⟩} + events (t + d) es

def notes (t : Duration) : List Voice → Multiset Note
  | [] => 0
  | v :: vs => events t v.events + notes t vs

theorem events_append (t : Duration) (xs ys : List Event) :
    events t (xs ++ ys) = events t xs + events (t + Voice.elapsed xs) ys := by
  induction xs generalizing t with
  | nil => simp [events, Voice.elapsed]
  | cons e xs ih => cases e <;> simp [events, ih, Voice.elapsed, Event.duration, add_assoc]

private theorem notes_append (t : Duration) (a b : List Voice) :
    notes t (a ++ b) = notes t a + notes t b := by
  induction a <;> simp_all [notes, add_assoc]

private theorem notes_delay (t d : Duration) (a : List Voice) :
    notes t (a.map (ScoreTree.delay d)) = notes (t + d) a := by
  induction a <;> simp_all [notes, ScoreTree.delay, events]

private theorem silent_pad (t d : Duration) (v : Voice) :
    events t (padTo d v).events = events t v.events := by
  unfold padTo
  dsimp only
  split
  · rfl
  · simp [events_append, events]

private theorem splice_notes (t d : Duration) (a b : List Voice) (h : Score.duration ⟨a⟩ ≤ d) :
    notes t (splice d a b) = notes t a + notes (t + d) b := by
  induction b generalizing a with
  | nil => simp [splice, notes]
  | cons w ws ih =>
    cases a with
    | nil =>
      have he : Voice.elapsed (Voice.mk []).events ≤ d := zero_le
      simp only [splice, notes, events_append, silent_pad, elapsed_padTo he, ih [] h,
        events, zero_add]
    | cons v vs =>
      have hv : Voice.elapsed v.events ≤ d := (le_max_left ..).trans h
      have ht : Score.duration ⟨vs⟩ ≤ d := (le_max_right ..).trans h
      rw [splice, notes, events_append, silent_pad, elapsed_padTo hv, ih vs ht, notes, notes]
      ac_rfl

variable {P D : Type*}

def collect (p : P → SpelledPitch) (l : D → PositiveDuration) (t : Duration) :
    ScoreTree P D → Multiset Note
  | .rest _ => 0
  | .note x d => {⟨t, (l d).val, p x⟩}
  | .seq a b => collect p l t a + collect p l (t + a.duration l) b
  | .par a b => collect p l t a + collect p l t b

private theorem lengths (l : D → PositiveDuration) (a : ScoreTree P D) :
    duration (fun d ↦ (l d).val) a = a.duration l := by
  induction a <;> simp_all [duration, ScoreTree.duration]

theorem notes_separate (p : P → SpelledPitch) (l : D → PositiveDuration)
    (t : Duration) (a : ScoreTree P D) :
    notes t (a.interpret p l).voices = collect p l t a := by
  induction a generalizing t with
  | rest | note => simp [ScoreTree.interpret, notes, events, collect]
  | seq a b ha hb => rw [ScoreTree.interpret, notes_append, notes_delay, ha, hb, collect]
  | par a b ha hb => rw [ScoreTree.interpret, notes_append, ha, hb, collect]

theorem notes_trackwise (p : P → SpelledPitch) (l : D → PositiveDuration)
    (t : Duration) (a : ScoreTree P D) :
    notes t (interpret p (fun d ↦ (l d).val) a).voices = collect p l t a := by
  induction a generalizing t with
  | rest | note => simp [interpret, notes, events, collect]
  | seq a b ha hb =>
    have h := duration_interpret p (fun d ↦ (l d).val) a
    rw [interpret, splice_notes _ _ _ _ h.le, ha, hb, lengths, collect]
  | par a b ha hb => rw [interpret, notes_append, ha, hb, collect]

theorem same_sound (p : P → SpelledPitch) (l : D → PositiveDuration) (a : ScoreTree P D) :
    let s := a.interpret p l
    let u := interpret p (fun d ↦ (l d).val) a
    s.duration = u.duration ∧ notes 0 s.voices = notes 0 u.voices := by
  intro s u
  unfold s u
  rw [ScoreTree.duration_interpret, duration_interpret, lengths, notes_separate, notes_trackwise]
  exact ⟨rfl, rfl⟩

def shift (d : Duration) (x : Note) : Note := { x with onset := d + x.onset }

theorem translate (p : P → SpelledPitch) (l : D → PositiveDuration) (a : ScoreTree P D)
    (d t : Duration) : collect p l (d + t) a = (collect p l t a).map (shift d) := by
  induction a generalizing t with
  | rest | note => simp [collect, shift]
  | seq a b ha hb => simp only [collect, add_assoc, ha, hb, Multiset.map_add]
  | par a b ha hb => simp only [collect, ha, hb, Multiset.map_add]

def Equivalent (p : P → SpelledPitch) (l : D → PositiveDuration) (a b : ScoreTree P D) :=
  a.duration l = b.duration l ∧ collect p l 0 a = collect p l 0 b

theorem Equivalent.combine {p : P → SpelledPitch} {l : D → PositiveDuration}
    {a b c d : ScoreTree P D} (h : Equivalent p l a b) (k : Equivalent p l c d) :
    Equivalent p l (.seq a c) (.seq b d) ∧ Equivalent p l (.par a c) (.par b d) := by
  have eq (t : Duration) : collect p l t c = collect p l t d := by
    simpa only [← translate, add_zero] using congrArg (Multiset.map (shift t)) k.2
  simp only [Equivalent, ScoreTree.duration, collect, h.1, h.2, k.1, eq, and_self]

theorem two_tracks (p q : SpelledPitch) (d : PositiveDuration) :
    let a : ScoreTree SpelledPitch PositiveDuration := .seq (.note p d) (.note q d)
    (a.interpret id id).voices.length = 2 ∧
    (interpret id Subtype.val a).voices.length = 1 := by
  simp [ScoreTree.interpret, interpret, length_splice]

end Musiclib.Core.Sounding
