import Syntax.Phrase.Schema
import Syntax.Phrase.Reduction
import Syntax.Harmony.Labels

namespace Musiclib.Syntax.Phrase.Schema
open Musiclib.Core

def move (i : Interval) : Event → Event
  | .note p d => .note (i.applyTo p) d
  | .rest d => .rest d

theorem relative_move (i : Interval) (k p : SpelledPitch) :
    relative (i.applyTo k) (i.applyTo p) = relative k p := by
  simp only [relative, Interval.applyTo, SpelledPitch.diatonic_ofCoordinates,
    SpelledPitch.chromatic_ofCoordinates, add_sub_add_right_eq_sub]

theorem span_move (i : Interval) (us : List Event) : span ⟨us.map (move i)⟩ = span ⟨us⟩ := by
  have d : Event.duration ∘ move i = Event.duration := by funext e; cases e <;> rfl
  simp [span, Voice.elapsed, d]

theorem pitches_move (i : Interval) (us : List Event) :
    pitches ⟨us.map (move i)⟩ = (pitches ⟨us⟩).map i.applyTo := by
  induction us with
  | nil => rfl
  | cons u us ih => cases u <;> simp [pitches, move] at ih ⊢ <;> exact ih

private theorem melody_move (i : Interval) (k : SpelledPitch) (ps : List SpelledPitch) :
    (ps.map i.applyTo).map (relative (i.applyTo k)) = ps.map (relative k) := by
  induction ps <;> simp [relative_move, *]

private theorem higher_move (i : Interval) (b : SpelledPitch) (ps : List SpelledPitch) :
    (ps.map i.applyTo).all ((i.applyTo b).chromatic < ·.chromatic) =
      ps.all (b.chromatic < ·.chromatic) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.all_cons, List.all_cons, ih]
    simp [Interval.applyTo]

theorem fit_move (i : Interval) (k : SpelledPitch) (plan : List Stage) (us bs : List Event) :
    fit (i.applyTo k) plan (us.map (move i)) (bs.map (move i)) = fit k plan us bs := by
  induction plan generalizing us bs with
  | nil => simp [fit]
  | cons s ss ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases b with
      | rest => rfl
      | note p d =>
        simp only [List.map_cons, move, fit, ← List.map_take, ← List.map_drop, pitches_move,
          span_move, relative_move, melody_move, higher_move, ih]

theorem replace_bass {k p : SpelledPitch} {d : Duration} {s : Stage} {ss : List Stage}
    {us bs : List Event} (h : fit k (s :: ss) us (.note p d :: bs) = true) (q : SpelledPitch) :
    fit k (s :: ss) us (.note q d :: bs) = true ↔ relative k q = relative k p ∧
      ∀ u ∈ pitches ⟨us.take s.melody.length⟩, q.chromatic < u.chromatic := by
  simp only [fit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [h.1.1.1.2]
  simp only [h.1.1.1.1, h.1.1.2, h.2, true_and, and_true]

theorem bass_length {k : SpelledPitch} {plan : List Stage} {us bs : List Event}
    (h : fit k plan us bs = true) : bs.length = plan.length := by
  induction plan generalizing us bs with
  | nil => cases bs <;> simp_all [fit]
  | cons s ss ih =>
    cases bs with
    | nil => simp [fit] at h
    | cons b bs =>
      cases b with
      | rest => simp [fit] at h
      | note p d => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

theorem passing_bass {k a c : SpelledPitch} {plan : List Stage} {us pre post : List Event}
    {d e g : Duration} (h : fit k plan us (pre ++ .note a (d + e) :: .note c g :: post) = true)
    (b : SpelledPitch) (passing : Ornament.passing a b c) :
    let bs := pre ++ .note a d :: .note b e :: .note c g :: post
    Voice.elapsed us = Voice.elapsed bs ∧ fit k plan us bs = false ∧
      Ornament.Cut Ornament.passing (pitches ⟨bs⟩)
        (pitches ⟨pre ++ .note a (d + e) :: .note c g :: post⟩) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [fit_elapsed _ _ _ _ h, Voice.elapsed_append, Voice.elapsed_append]
    simp [Voice.elapsed, Event.duration, add_assoc]
  · apply Bool.eq_false_iff.mpr
    intro bad
    have e₁ := bass_length h
    have e₂ := bass_length bad
    simp only [List.length_append, List.length_cons] at e₁ e₂
    omega
  · simp [pitches, List.filterMap_append]
    exact (Ornament.Cut.first passing).prepend _

theorem meyer_passing :
    let k : SpelledPitch := ⟨.C,0,4⟩
    let us : List Event :=
      [.note ⟨.C,0,5⟩ 1, .note ⟨.B,0,4⟩ 2, .note ⟨.F,0,5⟩ 1, .note ⟨.E,0,5⟩ 1]
    let c : Event := .note ⟨.C,0,3⟩ 1
    let b : Event := .note ⟨.B,0,2⟩ 1
    fit k meyer.stages us [c, .note ⟨.D,0,3⟩ 2, b, c] = true ∧
    fit k meyer.stages us [c, .note ⟨.D,0,3⟩ 1, c, b, c] = false ∧
    fit k meyer.stages us [c, .note ⟨.D,0,4⟩ 2, b, c] = true ∧
    fit k meyer.stages us [c, .note ⟨.D,0,5⟩ 2, b, c] = false := by decide +kernel

end Musiclib.Syntax.Phrase.Schema

namespace Musiclib.Syntax.Harmony.Figured
open Musiclib.Core

abbrev Point := Moment BassLine

def column (r : Practice) (x : Point) := registers r x.notes && ordered x.notes &&
  spaced r x.notes && satisfiesFigures x.label x.notes

variable {r : Practice} {x y z : Point} {xs ys : List Point}

theorem head_iff : figuredReading r (x :: y :: ys) = true ↔ column r x = true ∧
    voiceLeading r x.notes y.notes = true ∧ figuredReading r (y :: ys) = true := by
  simp only [figuredReading, adjacent, column, List.tail_cons, List.zip_cons_cons, List.all_cons,
    Bool.and_eq_true]
  tauto

theorem replace_iff (h : figuredReading r (x :: y :: z :: ys) = true) (u : Point) :
    figuredReading r (x :: u :: z :: ys) = true ↔ column r u = true ∧
      voiceLeading r x.notes u.notes = true ∧ voiceLeading r u.notes z.notes = true := by
  rw [head_iff, head_iff] at h ⊢
  exact ⟨fun q ↦ ⟨q.2.2.1, q.2.1, q.2.2.2.1⟩,
    fun q ↦ ⟨h.1, q.2.1, q.1, q.2.2, h.2.2.2.2⟩⟩

theorem insert_iff (h : figuredReading r (x :: z :: ys) = true) (u : Point) :
    figuredReading r (x :: u :: z :: ys) = true ↔ column r u = true ∧
      voiceLeading r x.notes u.notes = true ∧ voiceLeading r u.notes z.notes = true := by
  rw [head_iff] at h
  rw [head_iff, head_iff]
  exact ⟨fun q ↦ ⟨q.2.2.1, q.2.1, q.2.2.2.1⟩,
    fun q ↦ ⟨h.1, q.2.1, q.1, q.2.2, h.2.2⟩⟩

theorem prefix_iff (h : figuredReading r (xs ++ x :: ys) = true) (zs : List Point) :
    figuredReading r (xs ++ x :: zs) = true ↔ figuredReading r (x :: zs) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil =>
      rw [List.cons_append, List.nil_append, head_iff] at h ⊢
      simp only [h.1, h.2.1, true_and]
    | cons b xs =>
      rw [List.cons_append, List.cons_append, head_iff] at h ⊢
      exact ⟨fun q ↦ (ih h.2.2).mp q.2.2, fun q ↦ ⟨h.1, h.2.1, (ih h.2.2).mpr q⟩⟩

open Harmony.Examples in
theorem passing_column :
    let a : Point := ⟨0, 1, ⟨cMajor,0,0,[third,fifth]⟩,
      ⟨⟨.G,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,4⟩, ⟨.C,0,3⟩⟩⟩
    let b : Point := ⟨1, 2, ⟨cMajor,1,0,[third,fourth,sixth]⟩,
      ⟨⟨.G,0,4⟩, ⟨.F,0,4⟩, ⟨.B,0,3⟩, ⟨.D,0,3⟩⟩⟩
    let c : Point := ⟨2, 3, ⟨cMajor,2,0,[third,sixth]⟩,
      ⟨⟨.G,0,4⟩, ⟨.E,0,4⟩, ⟨.C,0,4⟩, ⟨.E,0,3⟩⟩⟩
    figuredReading chorale [{ a with stop := 2 }, c] = true ∧
    figuredReading chorale [a,b,c] = true ∧
    figuredReading chorale [a,{ b with label := ⟨cMajor,1,0,[third,fifth]⟩ },c] = false := by
  decide +kernel

end Musiclib.Syntax.Harmony.Figured
