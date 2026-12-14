import Syntax.Polyphony.DoubleFugue

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Meter

theorem Theme.elapsed_pos {a : Subject} (h : Theme a) : 0 < elapsed a := by
  cases a with
  | nil => simp [Theme] at h
  | cons x xs =>
    have e : elapsed (x :: xs) = x.2 + elapsed xs := by
      simp [elapsed, realize, Voice.elapsed, Event.duration]
    rw [e]
    exact add_pos_of_pos_of_nonneg (h.2.1 x (by simp)) zero_le

theorem Presentation.Valid.chronology {p : Presentation} {s : Score} {t : PitchClass12}
    (h : p.Valid s t) : p.lead.onset s < p.reply.onset s ∧ p.reply.onset s < p.finish s := by
  have pos := Theme.elapsed_pos h.1
  exact ⟨(lt_add_of_pos_right _ pos).trans_le h.2.2.2.2.2, lt_add_of_pos_right _ pos⟩

namespace DoubleFugue

inductive ExpositionMode where
  | successive
  | simultaneous
  deriving DecidableEq

abbrev Timing (f : DoubleFugue) (s : Score) : ExpositionMode → Prop
  | .successive => f.first.finish s ≤ f.second.lead.onset s
  | .simultaneous =>
    f.first.lead.onset s = f.second.lead.onset s ∧
    f.first.reply.onset s = f.second.reply.onset s ∧
    f.first.lead.voice ≠ f.second.lead.voice ∧ f.first.reply.voice ≠ f.second.reply.voice

def ValidWith (f : DoubleFugue) (mode : ExpositionMode) (s : Score) (jointMeter : Plan) :=
  (∀ v ∈ s.voices, ∀ e ∈ v.events, 0 < e.duration) ∧
  shape f.first.subject ≠ shape f.second.subject ∧
  f.first.Valid s f.tonic ∧ f.second.Valid s f.tonic ∧
  f.Timing s mode ∧ f.second.finish s ≤ f.upper.entry.onset s ∧
  f.Joint s ∧ Free jointMeter (f.combination s)

instance (f : DoubleFugue) (mode : ExpositionMode) (s : Score) (m : Plan) :
    Decidable (f.ValidWith mode s m) := by
  unfold ValidWith
  letI : Decidable (f.first.Valid s f.tonic) := inferInstance
  letI : Decidable (f.second.Valid s f.tonic) := inferInstance
  letI : Decidable (f.Timing s mode) := by cases mode <;> unfold Timing <;> infer_instance
  letI : Decidable (f.Joint s) := inferInstance
  letI : Decidable (Free m (f.combination s)) := inferInstance
  infer_instance

variable {f : DoubleFugue} {s : Score} {m : Plan} {mode : ExpositionMode}

theorem successive_iff (f : DoubleFugue) (s : Score) (m : Plan) :
    f.ValidWith .successive s m ↔ f.Valid s m := Iff.rfl

theorem ValidWith.independent (h : f.ValidWith mode s m) (i : Interval) :
    f.second.subject ≠ transpose i f.first.subject := by
  intro he
  apply h.2.1
  rw [he, transpose_shape]

theorem ValidWith.after_both (h : f.ValidWith mode s m) :
    f.first.finish s ≤ f.upper.entry.onset s ∧ f.second.finish s ≤ f.lower.entry.onset s := by
  obtain ⟨_, _, _, h₂, timing, start, joint, _⟩ := h
  have order : f.first.finish s ≤ f.second.finish s := by
    cases mode with
    | successive =>
      obtain ⟨h₁, h₂⟩ := Presentation.Valid.chronology h₂
      exact le_trans timing (h₁.trans h₂).le
    | simultaneous =>
      rw [Presentation.finish, Presentation.finish, timing.2.1, joint.2.2.1]
  exact ⟨order.trans start, start.trans_eq joint.2.1⟩

theorem ValidWith.successive_onsets (h : f.ValidWith .successive s m) :
    f.first.lead.onset s < f.second.lead.onset s := by
  obtain ⟨h₁, h₂⟩ := Presentation.Valid.chronology h.2.2.1
  exact (h₁.trans h₂).trans_le h.2.2.2.2.1

theorem ValidWith.simultaneous_not_valid (h : f.ValidWith .simultaneous s m) : ¬ f.Valid s m := by
  intro old
  exact (ValidWith.successive_onsets ((successive_iff f s m).mpr old)).ne h.2.2.2.2.1.1

namespace Example

def paired : DoubleFugue :=
  ⟨0, ⟨theme, ⟨1,0⟩, ⟨0,1⟩, .real⟩, ⟨secondTheme, ⟨3,0⟩, ⟨2,1⟩, .real⟩,
    ⟨⟨1,4⟩, ⟨0,0⟩⟩, ⟨⟨3,4⟩, ⟨0,0⟩⟩⟩

def pairedScore (replyEnd : SpelledPitch) : Score :=
  ⟨[⟨[.rest 3, .note ⟨.G,0,4⟩ 1, .note ⟨.B,0,4⟩ 1, .note replyEnd 1, .rest 3]⟩,
    ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.E,0,4⟩ 1, .note ⟨.G,0,4⟩ 1, .rest 3,
       .note ⟨.C,0,4⟩ 1, .note ⟨.E,0,4⟩ 1, .note ⟨.G,0,4⟩ 1]⟩,
    ⟨[.rest 3, .note ⟨.G,0,3⟩ 1, .note ⟨.E,0,3⟩ 1, .note ⟨.F,1,3⟩ 1, .rest 3]⟩,
    ⟨[.note ⟨.C,0,3⟩ 1, .note ⟨.A,0,2⟩ 1, .note ⟨.B,0,2⟩ 1, .rest 3,
       .note ⟨.C,0,3⟩ 1, .note ⟨.A,0,2⟩ 1, .note ⟨.B,0,2⟩ 1]⟩]⟩

def pairedGood := pairedScore ⟨.D,0,5⟩

def premature : DoubleFugue :=
  { paired with upper := ⟨⟨1,0⟩, ⟨0,0⟩⟩, lower := ⟨⟨3,0⟩, ⟨0,0⟩⟩ }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem simultaneous_only : paired.ValidWith .simultaneous pairedGood ⟨[full triple]⟩ ∧
    ¬ paired.Valid pairedGood ⟨[full triple]⟩ := by
  have h : paired.ValidWith .simultaneous pairedGood ⟨[full triple]⟩ := by decide +kernel
  exact ⟨h, h.simultaneous_not_valid⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem wrong_reply_or_premature :
    ¬ paired.ValidWith .simultaneous (pairedScore ⟨.D,-1,5⟩) ⟨[full triple]⟩ ∧
    premature.Joint pairedGood ∧ Free ⟨[full triple]⟩ (premature.combination pairedGood) ∧
    ¬ premature.ValidWith .simultaneous pairedGood ⟨[full triple]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Example
end DoubleFugue
end Musiclib.Syntax.Polyphony
