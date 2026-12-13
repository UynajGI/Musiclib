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

def possible (q : X → Y) (P : X → Z) (y : Y) : Set Z :=
  {z | ∃ x, q x = y ∧ P x = z}

theorem possible_refinement (q : X → Y) (context : X → W) (P : X → Z) (y : Y) (w : W) :
    possible (fun x ↦ (q x, context x)) P (y, w) ⊆ possible q P y := by
  rintro z ⟨x, h, hz⟩
  exact ⟨x, congrArg Prod.fst h, hz⟩

theorem allows_iff (q : X → Y) (P : X → Z) (R : Y → Set Z) :
    (∀ x, P x ∈ R (q x)) ↔ ∀ y, possible q P y ⊆ R y := by
  constructor
  · rintro h _ _ ⟨x, rfl, rfl⟩
    exact h x
  · exact fun h x ↦ h _ ⟨x, rfl, rfl⟩

theorem reception_iff (q : X → Y) (P : X → Z) (R : Y → Set Z) :
    (∀ x, (R (q x)).Nonempty ∧ R (q x) ⊆ {P x}) ↔
    ∃! f, Factors q P f ∧ ∀ y : Set.range q, R y.val = {f y} := by
  constructor
  · intro h
    have one (x : X) : R (q x) = {P x} := by
      obtain ⟨⟨z, hz⟩, sub⟩ := h x
      have he : z = P x := sub hz
      exact Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr (he ▸ hz))
    have unique := (unique_factor_iff q P).mpr (by
      intro x x' e
      have hx : P x ∈ R (q x) := by rw [one]; exact Set.mem_singleton _
      rw [e] at hx
      exact (h x').2 hx)
    obtain ⟨f, hf, uniq⟩ := unique
    refine ⟨f, ⟨hf, ?_⟩, fun g hg ↦ uniq g hg.1⟩
    rintro ⟨_, x, rfl⟩
    exact (one x).trans (congrArg (fun z ↦ ({z} : Set Z)) (hf x).symm)
  · rintro ⟨f, ⟨hf, hr⟩, _⟩ x
    have he := hr ⟨q x, x, rfl⟩
    change R (q x) = {f ⟨q x, x, rfl⟩} at he
    rw [hf x] at he
    rw [he]
    exact ⟨Set.singleton_nonempty _, Set.Subset.rfl⟩

end Musiclib.Math.Observation
