import Core.Time
import Mathlib.Algebra.Order.Ring.NNRat

/-! # Sequential and parallel scores with generic pitches and lengths -/

namespace Musiclib.Core

inductive ScoreTree (Pitch : Type*) (Length : Type*) where
  | rest (length : Length)
  | note (pitch : Pitch) (length : Length)
  | seq (left right : ScoreTree Pitch Length)
  | par (left right : ScoreTree Pitch Length)

abbrev PositiveDuration := {d : Duration // 0 < d}

namespace ScoreTree

variable {P D : Type*}

def duration (length : D → PositiveDuration) : ScoreTree P D → Duration
  | .rest d | .note _ d => (length d).val
  | .seq a b => duration length a + duration length b
  | .par a b => max (duration length a) (duration length b)

theorem duration_pos (length : D → PositiveDuration) (t : ScoreTree P D) : 0 < t.duration length := by
  induction t with
  | rest d | note _ d => exact (length d).property
  | seq _ _ ha hb => exact add_pos ha hb
  | par _ _ ha _ => exact lt_of_lt_of_le ha (le_max_left _ _)

/-- Delay an entire voice by inserting a rest before its first event. -/
def delay (d : Duration) (v : Voice) : Voice := ⟨.rest d :: v.events⟩

/-- Both subtrees start at zero in `par`. In `seq`, every right voice begins after the left ends. -/
def interpret (pitch : P → SpelledPitch) (length : D → PositiveDuration) : ScoreTree P D → Score
  | .rest d => ⟨[⟨[.rest (length d).val]⟩]⟩
  | .note p d => ⟨[⟨[.note (pitch p) (length d).val]⟩]⟩
  | .seq a b => ⟨(interpret pitch length a).voices ++
      (interpret pitch length b).voices.map (delay (duration length a))⟩
  | .par a b => ⟨(interpret pitch length a).voices ++ (interpret pitch length b).voices⟩

private theorem voices_ne_nil (pitch : P → SpelledPitch) (length : D → PositiveDuration)
    (t : ScoreTree P D) : (interpret pitch length t).voices ≠ [] := by
  induction t <;> simp_all [interpret]

private theorem duration_cons (v : Voice) (vs : List Voice) :
    Score.duration ⟨v :: vs⟩ = max (Voice.elapsed v.events) (Score.duration ⟨vs⟩) := rfl

private theorem duration_append (a b : List Voice) :
    Score.duration ⟨a ++ b⟩ = max (Score.duration ⟨a⟩) (Score.duration ⟨b⟩) := by
  induction a with
  | nil => simp
  | cons v vs ih => simp only [List.cons_append, duration_cons, ih, max_assoc]

private theorem duration_delay (d : Duration) (vs : List Voice) (hn : vs ≠ []) :
    Score.duration ⟨vs.map (delay d)⟩ = d + Score.duration ⟨vs⟩ := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil => simp [duration_cons, delay, Voice.elapsed, Event.duration]
    | cons w ws =>
      rw [List.map_cons, duration_cons, ih (by simp), duration_cons]
      change max (d + Voice.elapsed v.events) (d + _) = d + max _ _
      exact max_add_add_left _ _ _

/-- Interpretation preserves total duration for every nesting of sequential and parallel nodes. -/
theorem duration_interpret (pitch : P → SpelledPitch) (length : D → PositiveDuration)
    (t : ScoreTree P D) : (interpret pitch length t).duration = t.duration length := by
  induction t with
  | rest d => simp [interpret, duration, duration_cons, Voice.elapsed, Event.duration]
  | note p d => simp [interpret, duration, duration_cons, Voice.elapsed, Event.duration]
  | par a b ha hb => simp only [interpret, duration, duration_append, ha, hb]
  | seq a b ha hb =>
    simp only [interpret, duration, duration_append, duration_delay _ _ (voices_ne_nil _ _ b), ha, hb]
    exact max_eq_right (le_add_of_nonneg_right zero_le)

/-- Every emitted event, including padding before a sequential branch, has positive duration. -/
theorem event_duration_pos (pitch : P → SpelledPitch) (length : D → PositiveDuration)
    (t : ScoreTree P D) : ∀ v ∈ (interpret pitch length t).voices, ∀ e ∈ v.events,
      0 < e.duration := by
  induction t with
  | rest d => simpa [interpret, Event.duration] using (length d).property
  | note p d => simpa [interpret, Event.duration] using (length d).property
  | par a b ha hb =>
    intro v hv
    exact (List.mem_append.mp hv).elim (ha v) (hb v)
  | seq a b ha hb =>
    intro v hv
    obtain hv | hv := List.mem_append.mp hv
    · exact ha v hv
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      intro e he
      obtain rfl | he := List.mem_cons.mp he
      · exact duration_pos length a
      · exact hb w hw e he

/-- The shorter left voice ends at beat one. The final note enters after beat two. -/
example : (interpret (fun (_ : Unit) => ⟨.C, 0, 4⟩) id
    (.seq (.par (.rest ⟨1, by decide⟩) (.note () ⟨2, by decide⟩)) (.note () ⟨1, by decide⟩))).voices =
    [⟨[.rest 1]⟩, ⟨[.note ⟨.C, 0, 4⟩ 2]⟩, ⟨[.rest 2, .note ⟨.C, 0, 4⟩ 1]⟩] := by decide +kernel

end ScoreTree
end Musiclib.Core
