import Core.Pitch
import Mathlib.Data.NNRat.Defs

/-! # Exact musical time, metrical grouping, events and scores -/

namespace Musiclib.Core

/-- Nonnegative rational time measured in quarter notes. -/
abbrev Duration := NNRat
abbrev TimePoint := NNRat

/-- An ordered group can contain any number of beats, including nested groups. -/
inductive BeatTree where
  | beat (length : Duration)
  | group (children : List BeatTree)

namespace BeatTree

mutual
  def duration : BeatTree → Duration
    | .beat d => d
    | .group children => forestDuration children

  def forestDuration : List BeatTree → Duration
    | [] => 0
    | t :: ts => t.duration + forestDuration ts
end

/-- Rebracketing a forest preserves its elapsed time. -/
theorem duration_group_append (a b : List BeatTree) :
    duration (.group (a ++ b)) = duration (.group a) + duration (.group b) := by
  change forestDuration (a ++ b) = forestDuration a + forestDuration b
  induction a with
  | nil => simp [forestDuration]
  | cons t ts ih => simp [forestDuration, ih, add_assoc]

end BeatTree

/-- Events in a voice are sequential. Rests occupy time explicitly. -/
inductive Event where
  | note (pitch : SpelledPitch) (length : Duration)
  | rest (length : Duration)
  deriving DecidableEq

def Event.duration : Event → Duration
  | .note _ d | .rest d => d

structure Voice where
  events : List Event
  deriving DecidableEq

/-- The onset after consuming the prefix `events` from time zero. -/
def Voice.elapsed (events : List Event) : TimePoint := (events.map Event.duration).sum

theorem Voice.elapsed_append (xs ys : List Event) :
    elapsed (xs ++ ys) = elapsed xs + elapsed ys := by simp [elapsed]

/-- Ordered voices start together at zero; their end times may differ. -/
structure Score where
  voices : List Voice
  deriving DecidableEq

end Musiclib.Core
