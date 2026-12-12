import Syntax.Counterpoint.Fugue
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Syntax.Fugue

abbrev Theme (s : Subject) :=
  3 ≤ s.length ∧ (∀ p ∈ s, 0 < p.2) ∧ ∃ p ∈ s, ∃ q ∈ s, p.1.chromatic ≠ q.1.chromatic

def elapsed (s : Subject) := Voice.elapsed (realize s).events

def transpose (i : Interval) := remapPitch i.applyTo

theorem remap_elapsed (f : SpelledPitch → SpelledPitch) (s : Subject) :
    elapsed (remapPitch f s) = elapsed s := by
  simp [elapsed, realize, remapPitch, Voice.elapsed, Function.comp_def, Event.duration]

private theorem cancel_motion (i a b : Interval)
    (h : (⟨i.diatonic + a.diatonic, i.chromatic + a.chromatic⟩ : Interval) =
      ⟨b.diatonic + i.diatonic, b.chromatic + i.chromatic⟩) : a = b := by
  cases a
  cases b
  simp only [Interval.mk.injEq] at h ⊢
  omega

theorem transpose_interval (i : Interval) (p q : SpelledPitch) :
    Interval.between (i.applyTo p) (i.applyTo q) = Interval.between p q := by
  apply cancel_motion i
  have h := (Interval.between_trans p (i.applyTo p) (i.applyTo q)).symm.trans
    (Interval.between_trans p q (i.applyTo q))
  simp only [Interval.between_applyTo] at h
  exact h

def shape : Subject → List (Interval × Duration)
  | [] => []
  | (p,d) :: xs => (Interval.between p p, d) :: (xs.map fun q ↦ (Interval.between p q.1, q.2))

theorem transpose_shape (i : Interval) (s : Subject) : shape (transpose i s) = shape s := by
  cases s with
  | nil => rfl
  | cons x xs =>
    rcases x with ⟨p,d⟩
    simp [shape, transpose, remapPitch, Function.comp_def, transpose_interval]

structure Follower where
  entry : Entry
  interval : Interval

structure Canon where
  subject : Subject
  leader : Entry
  delay : Duration
  followers : List Follower

abbrev Canon.Valid (c : Canon) (s : Score) :=
  Theme c.subject ∧ c.leader.matches s c.subject ∧ 0 < c.delay ∧ c.delay < elapsed c.subject ∧
  0 < c.followers.length ∧ (c.leader.voice :: c.followers.map fun f ↦ f.entry.voice).Nodup ∧
  ∀ pair ∈ c.followers.zipIdx,
    pair.1.entry.matches s (transpose pair.1.interval c.subject) ∧
    pair.1.entry.onset s = c.leader.onset s + ((pair.2 : Duration) + 1) * c.delay

theorem Canon.overlap {c : Canon} {s : Score} (h : c.Valid s) (a b : Follower) (n : ℕ)
    (ha : (a,n) ∈ c.followers.zipIdx) (hb : (b,n+1) ∈ c.followers.zipIdx) :
    a.entry.onset s < b.entry.onset s ∧
      b.entry.onset s < a.entry.onset s + elapsed (transpose a.interval c.subject) := by
  have atIndex := h.2.2.2.2.2.2
  have next : b.entry.onset s = a.entry.onset s + c.delay := by
    rw [(atIndex (b,n+1) hb).2, (atIndex (a,n) ha).2]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  rw [next, transpose, remap_elapsed]
  exact ⟨lt_add_of_pos_right _ h.2.2.1, add_lt_add_right h.2.2.2.1 _⟩

namespace CanonExample

def imitation : Canon :=
  ⟨theme, ⟨0,0⟩, 1, [⟨⟨1,1⟩, ⟨4,7⟩⟩, ⟨⟨2,1⟩, ⟨7,12⟩⟩]⟩

def score (delay : Duration) (last : SpelledPitch) : Score :=
  ⟨[⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.E,0,4⟩ 1, .note ⟨.G,0,4⟩ 1]⟩,
    ⟨[.rest 1, .note ⟨.G,0,4⟩ 1, .note ⟨.B,0,4⟩ 1, .note ⟨.D,0,5⟩ 1]⟩,
    ⟨[.rest delay, .note ⟨.C,0,5⟩ 1, .note ⟨.E,0,5⟩ 1, .note last 1]⟩]⟩

theorem exact_entries : imitation.Valid (score 2 ⟨.G,0,5⟩) ∧
    ¬ imitation.Valid (score 3 ⟨.G,0,5⟩) ∧ ¬ imitation.Valid (score 2 ⟨.G,1,5⟩) ∧
    ¬ ({ imitation with delay := 3 } : Canon).Valid (score 2 ⟨.G,0,5⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end CanonExample
end Musiclib.Syntax.Polyphony
