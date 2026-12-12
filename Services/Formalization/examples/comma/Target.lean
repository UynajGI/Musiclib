import Lean
import Math.Global.Chinese

open Musiclib.Global.Chinese

abbrev PaperClaim : Prop :=
  (3/2 : ℚ)^12 / 2^7 = 531441/524288 ∧
  (pipe 12).val⁻¹ = 531441/524288 ∧ (1 : ℚ) < 531441/524288
