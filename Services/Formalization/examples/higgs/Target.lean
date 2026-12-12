import Lean
import Syntax.Counterpoint.Fugue

open Musiclib.Core Musiclib.Syntax.Fugue

abbrev PaperClaim : Prop := ∀ (t : PitchClass12) (p : SpelledPitch),
  Interval.between p (response t .real p) = ⟨4,7⟩
