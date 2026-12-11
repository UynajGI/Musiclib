import Core.Time
import Lean.Data.Json

/-! # Executable boundary between Lean scores and versioned score data -/

namespace Musiclib.ScoreIO
open Lean Musiclib.Core

deriving instance ToJson, FromJson for Letter
deriving instance ToJson, FromJson for SpelledPitch

structure EventData where
  pitch : Option SpelledPitch
  duration : Nat × Nat
  deriving ToJson, FromJson

structure ScoreData where
  version : Nat
  voices : List (List EventData)
  deriving ToJson, FromJson

def EventData.encode (event : Event) : EventData :=
  let pitch := match event with | .note p _ => some p | .rest _ => none
  ⟨pitch, event.duration.num, event.duration.den⟩

def EventData.decode (event : EventData) : Except String Event := do
  let (n, d) := event.duration
  if d = 0 then throw "duration denominator must be positive"
  let length := NNRat.divNat n d
  return match event.pitch with | some p => .note p length | none => .rest length

@[simp] theorem EventData.decode_encode (e : Event) : (encode e).decode = .ok e := by
  cases e <;> simp [encode, decode, Event.duration] <;> rfl

def ScoreData.encode (score : Score) : ScoreData :=
  ⟨1, score.voices.map fun voice => voice.events.map EventData.encode⟩

def ScoreData.decode (data : ScoreData) : Except String Score := do
  if data.version ≠ 1 then throw "unsupported score data version"
  let voices ← data.voices.mapM fun events => do
    return Voice.mk (← events.mapM EventData.decode)
  return ⟨voices⟩

private theorem mapM_ok {α : Type} (xs : List α) :
    xs.mapM (fun x => Except.ok (ε := String) x) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]; rfl

/-- Encoding every voice and decoding it recovers the original Lean score. -/
theorem ScoreData.decode_encode (score : Score) : (encode score).decode = .ok score := by
  rcases score with ⟨voices⟩
  simp [encode, decode, List.mapM_map, mapM_ok, Function.comp_def]
  change Score.mk <$> voices.mapM (fun v => Except.ok (ε := String) v) = .ok ⟨voices⟩
  rw [mapM_ok]
  rfl

/-- Two parallel voices in quarter-note units. MIDI merges the two upper spellings into key 61. -/
def exampleScore : Score := ⟨[
  ⟨[.note ⟨.C, 1, 4⟩ 1, .note ⟨.D, -1, 4⟩ 1]⟩,
  ⟨[.rest 1, .note ⟨.G, 0, 3⟩ 1]⟩]⟩

end Musiclib.ScoreIO
