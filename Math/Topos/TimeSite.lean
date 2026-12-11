import Core.Pitch
import Math.Topos.Denotator
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Order

/-! # The site of musical time windows and the sheaf of pitch-class assignments -/

namespace Musiclib.Math.Topos

open CategoryTheory TopologicalSpace Opposite
open Musiclib.Core (PitchClass12)

/-- Given a time space `X`, addresses are open windows and arrows are inclusions. -/
abbrev TimeWindow (X : TopCat.{0}) := Opens X

/-- The usual open-cover Grothendieck topology on time windows. -/
abbrev timeTopology (X : TopCat.{0}) : GrothendieckTopology (TimeWindow X) :=
  Opens.grothendieckTopology X

/-- A sieve covers `U` precisely when its domains contain every time in `U`. -/
theorem time_cover_iff {X : TopCat.{0}} {U : TimeWindow X} (S : Sieve U) :
    S ∈ timeTopology X U ↔ ∀ t ∈ U, ∃ (V : TimeWindow X) (f : V ⟶ U), S f ∧ t ∈ V :=
  Opens.mem_grothendieckTopology X

/-- Sections assign a 12-EDO pitch class independently at each time in a window. -/
abbrev pitchForm (X : TopCat.{0}) : FormSpace (TimeWindow X) :=
  TopCat.presheafToType X PitchClass12

/-- The pitch form is a sheaf for the specified coverage. -/
theorem pitchForm_isSheaf (X : TopCat.{0}) :
    CategoryTheory.Presheaf.IsSheaf (timeTopology X) (pitchForm X) :=
  TopCat.Presheaf.toType_isSheaf X PitchClass12

/-- Readdressing a pitch denotator along a window inclusion restricts the assignment. -/
theorem readdress_pitch_apply {X : TopCat.{0}} {U V : TimeWindow X} (d : Denotator (pitchForm X) U)
    (f : V ⟶ U) (t : V) : (d.readdress f).coordinate t = d.coordinate (f t) := rfl

/-- Local pitch assignments which agree at each common time have exactly one extension to `V`.
The hypotheses allow arbitrary index types, including the empty cover of the empty window. -/
theorem existsUnique_pitch_gluing {X : TopCat.{0}} {ι : Type} (V : TimeWindow X)
    (U : ι → TimeWindow X) (inc : ∀ i, U i ≤ V) (cover : V ≤ iSup U)
    (p : ∀ i, U i → PitchClass12)
    (agree : ∀ i j (t : X) (hi : t ∈ U i) (hj : t ∈ U j), p i ⟨t, hi⟩ = p j ⟨t, hj⟩) :
    ∃! s : V → PitchClass12, ∀ i (t : U i), s ⟨t.val, inc i t.property⟩ = p i t := by
  let F := TopCat.sheafToType X PitchClass12
  have compat : TopCat.Presheaf.IsCompatible F.obj U p := by
    intro i j
    funext t
    exact agree i j t.val t.property.1 t.property.2
  obtain ⟨s, hs, hu⟩ := F.existsUnique_gluing' U V (fun i => homOfLE (inc i)) cover p compat
  exact ⟨s, fun i => congrFun (hs i), fun g hg => hu g (fun i => funext (hg i))⟩

namespace ThreeBeats

/-- A phrase sampled at three successive beats in discrete time, numbered `0, 1, 2`. -/
abbrev time := TopCat.of (Fin 3)

/-- The opening window covers beats 0 and 1, and the closing window covers beats 1 and 2. -/
def window : Bool → TimeWindow time
  | false => ⟨{t : Fin 3 | t.val ≤ 1}, isOpen_discrete _⟩
  | true => ⟨{t : Fin 3 | 1 ≤ t.val}, isOpen_discrete _⟩

/-- The local melodies are C–E and E–G in pitch classes, sharing E on beat 1. -/
def phrase : (i : Bool) → window i → PitchClass12
  | false, t => if t.val.val = 0 then 0 else 4
  | true, t => if t.val.val = 1 then 4 else 7

theorem cover : (⊤ : TimeWindow time) ≤ iSup window := by
  intro t _
  apply Opens.mem_iSup.mpr
  by_cases h : t.val ≤ 1
  · exact ⟨false, h⟩
  · exact ⟨true, by change 1 ≤ t.val; omega⟩

theorem agree : ∀ i j (t : time) (hi : t ∈ window i) (hj : t ∈ window j),
    phrase i ⟨t, hi⟩ = phrase j ⟨t, hj⟩ := by
  intro i j t hi hj
  cases i <;> cases j
  · rfl
  · change t.val ≤ 1 at hi
    change 1 ≤ t.val at hj
    simp [phrase, show t.val = 1 by omega]
  · change 1 ≤ t.val at hi
    change t.val ≤ 1 at hj
    simp [phrase, show t.val = 1 by omega]
  · rfl

/-- The two independently specified phrases determine one assignment on all three beats. -/
theorem unique_melody : ∃! s : (⊤ : TimeWindow time) → PitchClass12,
    ∀ i (t : window i), s ⟨t.val, trivial⟩ = phrase i t :=
  existsUnique_pitch_gluing ⊤ window (fun _ => le_top) cover phrase agree

end ThreeBeats

end Musiclib.Math.Topos
