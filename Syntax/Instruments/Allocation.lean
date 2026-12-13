import Syntax.Instruments.Orchestration
import Syntax.Instruments.Texture
import Core.Sounding
import Mathlib.Data.Multiset.Filter

namespace Musiclib.Syntax.Instruments.Texture
open Musiclib.Core

inductive Role where
  | melody | bass | inner
  deriving DecidableEq

structure Label where
  role : Role
  desk : Desk
  technique : Technique
  deriving DecidableEq

abbrev Layer := Multiset (Label × Sounding.Note)

def mark (r : Role) (c : Chair) (t : Duration) : Layer :=
  (Sounding.events t (c.desk.player.concertVoice c.music).events).map
    (Prod.mk ⟨r, c.desk, c.articulation⟩)

def arrange (t : Duration) : List (Role × Chair) → Layer
  | [] => 0
  | (r, c) :: cs => mark r c t + arrange t cs

theorem forget (t : Duration) (cs : List (Role × Chair)) :
    (arrange t cs).map Prod.snd =
      Sounding.notes t (concertScore (cs.map fun c ↦ c.2.part)).voices := by
  induction cs with
  | nil => simp [arrange, concertScore, Sounding.notes]
  | cons c cs ih =>
    obtain ⟨r, c⟩ := c
    rw [arrange, Multiset.map_add, ih]
    have h : Prod.snd ∘ Prod.mk (α := Label) (β := Sounding.Note)
        ⟨r, c.desk, c.articulation⟩ = id := rfl
    simp [mark, Multiset.map_map, h, concertScore, Chair.part, Sounding.notes]

def sectionOf (f : Label → Bool) (m : Layer) := m.filter fun a ↦ f a.1 = true

theorem reassemble (f : Label → Bool) (m : Layer) :
    sectionOf f m + sectionOf (fun k ↦ !f k) m = m := by
  simpa [sectionOf] using
    Multiset.filter_add_not (fun a : Label × Sounding.Note ↦ f a.1 = true) m

theorem multiplicity (f : Label → Bool) (a : Label × Sounding.Note) (m n : Layer) :
    (sectionOf f (m + n)).count a = if f a.1 then m.count a + n.count a else 0 := by
  rw [sectionOf, Multiset.count_filter, Multiset.count_add]

theorem sections_iff (m n : Layer) :
    m = n ↔ ∀ k : Label, sectionOf (· == k) m = sectionOf (· == k) n := by
  refine ⟨fun h _ ↦ by rw [h], fun h ↦ Multiset.ext.mpr ?_⟩
  intro a
  have e := congrArg (Multiset.count a) (h a.1)
  simpa [sectionOf, Multiset.count_filter] using e

def keep (f : SpelledPitch → Bool) : Event → Event
  | .note p d => if f p then .note p d else .rest d
  | .rest d => .rest d

def select (f : SpelledPitch → Bool) (c : Chair) : Chair :=
  { c with music := ⟨c.music.events.map (keep f)⟩ }

theorem elapsed (f : SpelledPitch → Bool) (c : Chair) :
    Voice.elapsed (select f c).music.events = Voice.elapsed c.music.events := by
  have h : Event.duration ∘ keep f = Event.duration := by
    funext e
    cases e with
    | rest => rfl
    | note p d => cases hf : f p <;> simp [keep, hf, Event.duration]
  simp [Voice.elapsed, select, List.map_map, h]

private theorem divide (f : SpelledPitch → Bool) (i : Instrument) (t : Duration)
    (es : List Event) :
    Sounding.events t ((es.map (keep f)).map i.concertEvent) +
      Sounding.events t ((es.map (keep fun p ↦ !f p)).map i.concertEvent) =
        Sounding.events t (es.map i.concertEvent) := by
  induction es generalizing t with
  | nil => simp [Sounding.events]
  | cons e es ih =>
    cases e with
    | rest d => exact ih (t + d)
    | note p d =>
      cases hf : f p <;>
        simp only [List.map_cons, keep, hf, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Instrument.concertEvent, Sounding.events]
      · rw [add_left_comm, ih]
      · rw [add_assoc, ih]

theorem split_chair (r : Role) (f : SpelledPitch → Bool) (c : Chair) (t : Duration) :
    mark r (select f c) t + mark r (select (fun p ↦ !f p) c) t = mark r c t := by
  simp only [mark, select, Instrument.concertVoice, ← Multiset.map_add, divide]

theorem split_ensemble (r : Role) (f : SpelledPitch → Bool) (c : Chair) (t : Duration)
    (cs : List (Role × Chair)) :
    arrange t ((r, select f c) :: (r, select (fun p ↦ !f p) c) :: cs) =
      arrange t ((r, c) :: cs) := by
  rw [arrange, arrange, ← add_assoc, split_chair, arrange]

def frame (t : Duration) (m : Multiset Sounding.Note) : Multiset SpelledPitch :=
  (m.filter fun n ↦ n.onset ≤ t ∧ t < n.onset + n.length).map Sounding.Note.pitch

theorem frame_add (t : Duration) (m n : Multiset Sounding.Note) :
    frame t (m + n) = frame t m + frame t n := by
  simp only [frame, Multiset.filter_add, Multiset.map_add]

theorem one_note (t s d : Duration) (p : SpelledPitch) :
    frame t {⟨s, d, p⟩} = if s ≤ t ∧ t < s + d then {p} else 0 := by
  rw [frame, Multiset.filter_singleton]
  dsimp only
  split <;> simp

theorem sustained_frame (t s d e : Duration) (p : SpelledPitch) :
    frame t {⟨s, d + e, p⟩} = frame t {⟨s, d, p⟩} + frame t {⟨s + d, e, p⟩} := by
  simp only [one_note, ← add_assoc]
  rcases lt_or_ge t (s + d) with h | h
  · have before : t < s + d + e := h.trans_le (le_add_of_nonneg_right zero_le)
    simp [h, before, h.not_ge]
  · have after : s ≤ t := (le_add_of_nonneg_right zero_le).trans h
    simp [h, after, h.not_gt]

namespace Example

def lower : Voice := ⟨[.note ⟨.C, 0, 4⟩ 2, .note ⟨.D, 0, 4⟩ 1]⟩
def upper : Voice := ⟨[.note ⟨.G, 0, 4⟩ 1, .note ⟨.A, 0, 4⟩ 2]⟩
def lowerRepeat : Voice := ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.C, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 1]⟩
def upperRepeat : Voice := ⟨[.note ⟨.G, 0, 4⟩ 1, .note ⟨.A, 0, 4⟩ 1, .note ⟨.A, 0, 4⟩ 1]⟩

theorem same_frames (t : Duration) :
    frame t (Sounding.notes 0 [lower, upper]) =
      frame t (Sounding.notes 0 [lowerRepeat, upperRepeat]) := by
  have c := sustained_frame t 0 1 1 ⟨.C, 0, 4⟩
  have a := sustained_frame t 1 1 1 ⟨.A, 0, 4⟩
  norm_num [lower, upper, lowerRepeat, upperRepeat, Sounding.notes, Sounding.events,
    frame_add] at c a ⊢
  rw [c, a]
  ac_rfl

theorem different_entries :
    Polyphonic lower upper ∧ ¬ Homorhythmic lower upper ∧
    Homorhythmic lowerRepeat upperRepeat ∧ ¬ Polyphonic lowerRepeat upperRepeat ∧
    (Sounding.notes 0 [lower, upper]).card = 4 ∧
    (Sounding.notes 0 [lowerRepeat, upperRepeat]).card = 6 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;>
    simp [Sounding.notes, Sounding.events, lower, upper, lowerRepeat, upperRepeat]

end Example
end Musiclib.Syntax.Instruments.Texture
