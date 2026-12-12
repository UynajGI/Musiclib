import Syntax.Polyphony.Canon
import Syntax.Polyphony.Free

namespace Musiclib.Syntax.Polyphony
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Meter

structure Presentation where
  subject : Subject
  lead : Entry
  reply : Entry
  kind : Answer

def Presentation.finish (p : Presentation) (s : Score) : Duration :=
  p.reply.onset s + elapsed p.subject

abbrev Presentation.Valid (p : Presentation) (s : Score) (tonic : PitchClass12) :=
  Theme p.subject ∧ (p.subject.head?.map fun a ↦ a.1.pitchClass) = some tonic ∧
  p.lead.voice ≠ p.reply.voice ∧ p.lead.matches s p.subject ∧
  p.reply.matches s (answer tonic p.kind p.subject) ∧
  p.lead.onset s + elapsed p.subject ≤ p.reply.onset s

structure DoubleFugue where
  tonic : PitchClass12
  first : Presentation
  second : Presentation
  upper : Follower
  lower : Follower

namespace DoubleFugue

def excerpt (e : Entry) (s : Score) (n : ℕ) : Voice :=
  ⟨((e.events s).drop e.offset).take n⟩

def combination (f : DoubleFugue) (s : Score) : Score :=
  ⟨[excerpt f.upper.entry s f.first.subject.length,
    excerpt f.lower.entry s f.second.subject.length]⟩

abbrev Joint (f : DoubleFugue) (s : Score) :=
  f.upper.entry.voice ≠ f.lower.entry.voice ∧
  f.upper.entry.onset s = f.lower.entry.onset s ∧
  elapsed f.first.subject = elapsed f.second.subject ∧
  f.upper.entry.matches s (transpose f.upper.interval f.first.subject) ∧
  f.lower.entry.matches s (transpose f.lower.interval f.second.subject)

def Valid (f : DoubleFugue) (s : Score) (jointMeter : Plan) :=
  (∀ v ∈ s.voices, ∀ e ∈ v.events, 0 < e.duration) ∧
  shape f.first.subject ≠ shape f.second.subject ∧
  f.first.Valid s f.tonic ∧ f.second.Valid s f.tonic ∧
  f.first.finish s ≤ f.second.lead.onset s ∧ f.second.finish s ≤ f.upper.entry.onset s ∧
  f.Joint s ∧ Free jointMeter (f.combination s)

instance (f : DoubleFugue) (s : Score) (m : Plan) : Decidable (f.Valid s m) := by
  unfold Valid
  letI : Decidable (f.first.Valid s f.tonic) := inferInstance
  letI : Decidable (f.second.Valid s f.tonic) := inferInstance
  letI : Decidable (f.Joint s) := inferInstance
  letI : Decidable (Free m (f.combination s)) := inferInstance
  infer_instance

theorem independent {f : DoubleFugue} {s : Score} {m : Plan} (h : f.Valid s m) (i : Interval) :
    f.second.subject ≠ transpose i f.first.subject := by
  intro he
  unfold Valid at h
  apply h.2.1
  rw [he, transpose_shape]

private theorem excerpt_duration {e : Entry} {s : Score} {i : Interval} {a : Subject}
    (h : e.matches s (transpose i a)) :
    Voice.elapsed (excerpt e s a.length).events = elapsed a := by
  have eq := h.2.2
  have len : (transpose i a).length = a.length := by simp [transpose, remapPitch]
  rw [len] at eq
  unfold excerpt
  dsimp only
  rw [eq]
  exact remap_elapsed i.applyTo a

theorem common_release {f : DoubleFugue} {s : Score} (h : f.Joint s) :
    f.upper.entry.onset s + Voice.elapsed (excerpt f.upper.entry s f.first.subject.length).events =
      f.lower.entry.onset s +
        Voice.elapsed (excerpt f.lower.entry s f.second.subject.length).events := by
  rw [h.2.1, excerpt_duration h.2.2.2.1, excerpt_duration h.2.2.2.2, h.2.2.1]

namespace Example

def secondTheme : Subject := [(⟨.C,0,3⟩,1), (⟨.A,0,2⟩,1), (⟨.B,0,2⟩,1)]

def design : DoubleFugue :=
  ⟨0, ⟨theme, ⟨0,0⟩, ⟨1,1⟩, .real⟩, ⟨secondTheme, ⟨0,4⟩, ⟨1,5⟩, .real⟩,
    ⟨⟨0,8⟩, ⟨0,0⟩⟩, ⟨⟨1,8⟩, ⟨0,0⟩⟩⟩

def score (last : SpelledPitch) : Score :=
  ⟨[⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.E,0,4⟩ 1, .note ⟨.G,0,4⟩ 1, .rest 3,
       .note ⟨.C,0,3⟩ 1, .note ⟨.A,0,2⟩ 1, .note ⟨.B,0,2⟩ 1, .rest 3,
       .note ⟨.C,0,4⟩ 1, .note ⟨.E,0,4⟩ 1, .note ⟨.G,0,4⟩ 1]⟩,
    ⟨[.rest 3, .note ⟨.G,0,4⟩ 1, .note ⟨.B,0,4⟩ 1, .note ⟨.D,0,5⟩ 1, .rest 3,
       .note ⟨.G,0,3⟩ 1, .note ⟨.E,0,3⟩ 1, .note ⟨.F,1,3⟩ 1,
       .note ⟨.C,0,3⟩ 1, .note ⟨.A,0,2⟩ 1, .note last 1]⟩]⟩

def good := score ⟨.B,0,2⟩

def wrongNote := score ⟨.B,-1,2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem separate_then_joint : design.Valid good ⟨[full triple]⟩ ∧
    design.first.Valid wrongNote 0 ∧ design.second.Valid wrongNote 0 ∧
    ¬ design.Valid wrongNote ⟨[full triple]⟩ ∧
    ¬ ({ design with lower := ⟨⟨0,4⟩, ⟨0,0⟩⟩ } : DoubleFugue).Joint good ∧
    ¬ design.Valid good ⟨[full common]⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Example
end DoubleFugue
end Musiclib.Syntax.Polyphony
