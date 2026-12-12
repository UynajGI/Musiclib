import Lean
import Math.Transformational.GIS

open Musiclib.Transformational

abbrev PaperClaim : Prop := ∀ (S G : Type) [Group G],
  Nonempty (GIS S G) ↔ Nonempty (SimplyTransitive S G)
