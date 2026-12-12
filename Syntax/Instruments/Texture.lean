import Syntax.Instruments.Ensemble

namespace Musiclib.Syntax.Instruments.Texture
open Musiclib.Core

abbrev Moving (v : Voice) :=
  ∃ a ∈ line 0 v, ∃ b ∈ line 0 v, a.start < b.start ∧ a.pitch.chromatic ≠ b.pitch.chromatic

abbrev Interleaves (first other : Voice) :=
  ∃ a ∈ line 0 first, ∃ b ∈ line 0 other, a.start < b.start ∧ b.start < a.stop

abbrev Polyphonic (v w : Voice) :=
  Moving v ∧ Moving w ∧ Interleaves v w ∧ Interleaves w v

abbrev Homorhythmic (v w : Voice) :=
  Moving v ∧ (∃ a ∈ line 0 v, ∃ b ∈ line 0 w,
    a.overlaps b ∧ a.pitch.chromatic ≠ b.pitch.chromatic) ∧
  (∀ a ∈ line 0 v, ∃ b ∈ line 0 w, a.start = b.start ∧ a.stop = b.stop) ∧
  (∀ b ∈ line 0 w, ∃ a ∈ line 0 v, a.start = b.start ∧ a.stop = b.stop)

abbrev Accompanied (lead back : Part) (band margin : ℕ) :=
  Moving lead.written ∧ 0 < margin ∧ Balanced lead [back] band margin ∧
    (∀ n ∈ line 0 lead.written, ∃ m ∈ line 0 back.written, n.overlaps m)

abbrev PedalBass (bass upper : Voice) :=
  Moving upper ∧ ∃ n ∈ line 0 bass, ∀ a ∈ line 0 upper,
    n.start ≤ a.start ∧ a.stop ≤ n.stop ∧ n.pitch.chromatic < a.pitch.chromatic

theorem pedal_interleaves {bass upper : Voice} (h : PedalBass bass upper)
    (pos : ∀ a ∈ line 0 upper, a.start < a.stop) : Interleaves bass upper := by
  obtain ⟨⟨a, ha, b, hb, hab, _⟩, n, hn, covers⟩ := h
  exact ⟨n, hn, b, hb, lt_of_le_of_lt (covers a ha).1 hab,
    lt_of_lt_of_le (pos b hb) (covers b hb).2.1⟩

theorem polyphonic_comm {v w : Voice} (h : Polyphonic v w) : Polyphonic w v :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

abbrev BrokenChord (chord : List PitchClass12) (v : Voice) :=
  (∃ p ∈ chord, ∃ q ∈ chord, p ≠ q) ∧
  (∀ n ∈ line 0 v, n.start < n.stop ∧ n.pitch.pitchClass ∈ chord) ∧
  (∀ p ∈ chord, ∃ n ∈ line 0 v, n.pitch.pitchClass = p)

theorem broken_coverage {chord : List PitchClass12} {v : Voice} (h : BrokenChord chord v)
    (p : PitchClass12) : p ∈ chord ↔ ∃ n ∈ line 0 v, n.pitch.pitchClass = p := by
  refine ⟨h.2.2 p, ?_⟩
  rintro ⟨n, hn, rfl⟩
  exact (h.2.1 n hn).2

def strokes (period : Duration) (p q : SpelledPitch) : List Event → Bool
  | [] => true
  | e :: es => decide (e = .note p period) && strokes period q p es

abbrev Tremolo (period : Duration) (p q : SpelledPitch) (v : Voice) :=
  0 < period ∧ 4 ≤ v.events.length ∧ strokes period p q v.events = true

theorem strokes_elapsed (d : Duration) (p q : SpelledPitch) (es : List Event)
    (h : strokes d p q es = true) : Voice.elapsed es = es.length • d := by
  induction es generalizing p q with
  | nil => simp [Voice.elapsed]
  | cons e es ih =>
    simp only [strokes, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := ih q p h.2
    unfold Voice.elapsed at ht ⊢
    rw [h.1, List.length_cons, succ_nsmul, List.map_cons, List.sum_cons, Event.duration,
      ht, add_comm]

namespace Example

def tune : Voice := ⟨[.note ⟨.C, 0, 4⟩ 2, .note ⟨.E, 0, 4⟩ 2]⟩

def parallelLine : Voice := ⟨[.note ⟨.G, 0, 3⟩ 2, .note ⟨.C, 0, 4⟩ 2]⟩

def staggered : Voice := ⟨[.rest 1, .note ⟨.G, 0, 3⟩ 2, .note ⟨.F, 0, 3⟩ 1]⟩

def bass : Voice := ⟨[.note ⟨.C, 0, 3⟩ 4]⟩

theorem entries : Homorhythmic tune parallelLine ∧ ¬ Polyphonic tune parallelLine ∧
    Polyphonic tune staggered ∧ ¬ Homorhythmic tune staggered := by decide +kernel

theorem sustained : PedalBass bass tune ∧ ¬ PedalBass parallelLine tune := by decide +kernel

theorem melody_and_bass :
    Accompanied { EnsembleExample.lead with written := tune }
      { EnsembleExample.backing with written := bass } 1 1 := by decide +kernel

def broken : Voice :=
  ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.G, 0, 4⟩ 1, .note ⟨.E, 0, 4⟩ 1]⟩

theorem chord_quality : BrokenChord [0, 4, 7] broken ∧ ¬ BrokenChord [0, 3, 7] broken := by
  decide +kernel

def fast : Duration := NNRat.divNat 1 8

def alternation : Voice :=
  ⟨[.note ⟨.C, 0, 4⟩ fast, .note ⟨.G, 0, 4⟩ fast,
    .note ⟨.C, 0, 4⟩ fast, .note ⟨.G, 0, 4⟩ fast]⟩

theorem measured : Tremolo fast ⟨.C, 0, 4⟩ ⟨.G, 0, 4⟩ alternation ∧
    ¬ Tremolo fast ⟨.C, 0, 4⟩ ⟨.C, 0, 4⟩ alternation := by decide +kernel

end Example
end Musiclib.Syntax.Instruments.Texture
