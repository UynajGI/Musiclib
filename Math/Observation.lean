import Core.Pitch
import Mathlib.Data.Set.Function

namespace Musiclib.Math.Observation

variable {X Y Z W : Type*}

def Factors (q : X → Y) (P : X → Z) (f : Set.range q → Z) : Prop :=
  ∀ x, f ⟨q x, x, rfl⟩ = P x

theorem unique_factor_iff (q : X → Y) (P : X → Z) :
    (∃! f, Factors q P f) ↔ ∀ x y, q x = q y → P x = P y := by
  constructor
  · rintro ⟨f, hf, _⟩ x y h
    rw [← hf x, ← hf y]
    exact congrArg f (Subtype.ext h)
  · intro h
    let f : Set.range q → Z := fun y ↦ P (Classical.choose y.property)
    have hf : Factors q P f := fun x ↦ h _ x (Classical.choose_spec
      (show q x ∈ Set.range q from ⟨x, rfl⟩))
    refine ⟨f, hf, fun g hg ↦ ?_⟩
    funext y
    obtain ⟨y, x, rfl⟩ := y
    exact (hg x).trans (hf x).symm

theorem refine_observation (q : X → Y) (context : X → W) (P : X → Z)
    (h : ∃! f, Factors q P f) : ∃! f, Factors (fun x ↦ (q x, context x)) P f :=
  (unique_factor_iff _ _).mpr fun x y e ↦
    (unique_factor_iff q P).mp h x y (congrArg Prod.fst e)

open Musiclib.Core in
theorem enharmonic_loss :
    (∃! f, Factors SpelledPitch.chromatic SpelledPitch.pitchClass f) ∧
    ¬ ∃! f, Factors SpelledPitch.chromatic SpelledPitch.letter f := by
  rw [unique_factor_iff, unique_factor_iff]
  exact ⟨fun _ _ h ↦ congrArg (fun c : ℤ ↦ (c : PitchClass12)) h,
    fun h ↦ absurd (h ⟨.C, 1, 4⟩ ⟨.D, -1, 4⟩ (by decide)) (by decide)⟩

end Musiclib.Math.Observation
