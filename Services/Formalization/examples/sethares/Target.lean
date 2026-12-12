import Lean
import Math.Acoustics.Roughness

open Musiclib.Acoustics

abbrev PaperClaim : Prop := ∀ (B : Band) (p q : Partial),
  p.1 = q.1 → roughness B p q = 0
