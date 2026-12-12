import Core.Time

namespace Musiclib.Syntax.Styles.Game
open Musiclib.Core

structure Segment where
  bpm : ℕ
  bars : ℕ
  score : Score
  deriving DecidableEq

abbrev OnGrid (bar : ℕ) (s : Segment) :=
  0 < bar ∧ 0 < s.bpm ∧ 0 < s.bars ∧ s.score.voices ≠ [] ∧
  ∀ v ∈ s.score.voices, Voice.elapsed v.events = ((bar * s.bars : ℕ) : Duration) ∧
    (∀ e ∈ v.events, 0 < e.duration)

def joins (limit : ℕ) : Option Event → Option Event → Bool
  | some (.note p _), some (.note q _) => decide ((q.chromatic - p.chromatic).natAbs ≤ limit)
  | _, _ => false

abbrev Loop (bar limit : ℕ) (s : Segment) :=
  OnGrid bar s ∧ ∀ v ∈ s.score.voices, joins limit v.events.getLast? v.events.head? = true

theorem loop_length {bar limit : ℕ} {s : Segment} (h : Loop bar limit s)
    {v w : Voice} (hv : v ∈ s.score.voices) (hw : w ∈ s.score.voices) :
    Voice.elapsed (v.events ++ v.events) = Voice.elapsed (w.events ++ w.events) := by
  rw [Voice.elapsed_append, Voice.elapsed_append, (h.1.2.2.2.2 v hv).1, (h.1.2.2.2.2 w hw).1]

abbrev NextBar (bar request index : ℕ) :=
  0 < bar ∧ request ≤ bar * index ∧ bar * index < request + bar

theorem next_unique {bar request i j : ℕ} (h : NextBar bar request i)
    (k : NextBar bar request j) : i = j := by
  obtain ⟨_, hi, hi'⟩ := h
  obtain ⟨_, hj, hj'⟩ := k
  rcases lt_trichotomy i j with lt | eq | gt
  · have hg := Nat.mul_le_mul_left bar (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at hg
    omega
  · exact eq
  · have hg := Nat.mul_le_mul_left bar (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at hg
    omega

def entryNote (s : Segment) := s.score.voices.head?.bind fun v ↦ v.events.head?
def exitNote (s : Segment) := s.score.voices.head?.bind fun v ↦ v.events.getLast?

abbrev Transition (bar limit request : ℕ) (a b : Segment) :=
  OnGrid bar a ∧ OnGrid bar b ∧ a.bpm = b.bpm ∧ a.score ≠ b.score ∧
  NextBar bar request a.bars ∧ joins limit (exitNote a) (entryNote b) = true

abbrev Layering (bar limit : ℕ) (a b : Segment) (extra : List Voice) :=
  Loop bar limit a ∧ Loop bar limit b ∧ a.bpm = b.bpm ∧ a.bars = b.bars ∧
  extra ≠ [] ∧ b.score.voices = a.score.voices ++ extra

theorem more_layers {bar limit : ℕ} {a b : Segment} {extra : List Voice}
    (h : Layering bar limit a b extra) : a.score.voices.length < b.score.voices.length := by
  obtain ⟨_, _, _, _, ne, eq⟩ := h
  rw [eq, List.length_append]
  have pos := List.length_pos_iff.mpr ne
  omega

structure Controls where
  threshold : ℕ
  bar : ℕ
  limit : ℕ
  quiet : Segment
  alert : Segment

abbrev Selection (c : Controls) (level : ℕ) (s : Segment) :=
  (level < c.threshold ∧ s = c.quiet) ∨ (c.threshold ≤ level ∧ s = c.alert)

abbrev Interactive (c : Controls) (initial final request : ℕ) (a b : Segment) :=
  Selection c initial a ∧ Selection c final b ∧ Transition c.bar c.limit request a b

theorem threshold_crossed {c : Controls} {initial final request : ℕ} {a b : Segment}
    (h : Interactive c initial final request a b) :
    (initial < c.threshold ∧ c.threshold ≤ final) ∨
      (c.threshold ≤ initial ∧ final < c.threshold) := by
  have changed := h.2.2.2.2.2.1
  rcases h.1 with ⟨lo, ha⟩ | ⟨hi, ha⟩ <;> rcases h.2.1 with ⟨lo', hb⟩ | ⟨hi', hb⟩
  · exact False.elim (changed (congrArg Segment.score (ha.trans hb.symm)))
  · exact Or.inl ⟨lo, hi'⟩
  · exact Or.inr ⟨hi, lo'⟩
  · exact False.elim (changed (congrArg Segment.score (ha.trans hb.symm)))

private def low : Voice := ⟨[.note ⟨.C, 0, 3⟩ 2, .note ⟨.D, 0, 3⟩ 2]⟩
private def high : Voice := ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 3]⟩
private def calm : Segment := ⟨100, 1, ⟨[low]⟩⟩
private def intense : Segment := ⟨100, 1, ⟨[⟨[.note ⟨.E, 0, 3⟩ 2, .note ⟨.D, 0, 3⟩ 2]⟩]⟩⟩
private def layered : Segment := ⟨100, 1, ⟨[low, high]⟩⟩
private def combat : Controls := ⟨70, 4, 2, calm, intense⟩

theorem layer_examples : Loop 4 2 calm ∧ ¬ Loop 4 1 calm ∧ Layering 4 2 calm layered [high] ∧
    ¬ Layering 4 2 calm { layered with bpm := 110 } [high] ∧
    ¬ Loop 4 2 ⟨100, 1, ⟨[low, ⟨[.note ⟨.C, 0, 4⟩ 3]⟩]⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem responsive_cut : Interactive combat 60 70 3 calm intense ∧
    Interactive combat 99 20 4 intense calm ∧ ¬ Interactive combat 60 69 3 calm intense ∧
    ¬ Interactive combat 60 70 5 calm intense ∧ ¬ Transition 4 1 3 calm intense := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Styles.Game
