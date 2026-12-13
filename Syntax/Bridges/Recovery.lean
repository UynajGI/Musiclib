import Math.Observation
import Math.Sound.Identification
import Syntax.Analysis.Semiotics
import Syntax.EnsembleChecks

namespace Musiclib.Syntax.Bridges.Recovery
open Musiclib.Core Musiclib.Math.Observation

variable {X Y Z W : Type*}

theorem contrast (q : X → Y) (g : Y → Z) (p : X → W) {x y : X}
    (e : q x = q y) (ne : p x ≠ p y) :
    (∃! f, Factors q (g ∘ q) f) ∧ ¬ ∃! f, Factors q p f := by
  rw [unique_factor_iff, unique_factor_iff]
  exact ⟨fun _ _ h ↦ congrArg g h, fun h ↦ ne (h x y e)⟩

open Harmony.Examples in
theorem cadence :
    (∃! f, Factors outer (fun s ↦ (outer s).bind (fun p ↦ p.cadence? cMajor.tonic)) f) ∧
    ¬ ∃! f, Factors outer cadenceTask.accepts f := by
  apply contrast outer (fun v ↦ v.bind (fun p ↦ p.cadence? cMajor.tonic)) _ inner_parts_matter.1
  rw [inner_parts_matter.2.2.1, inner_parts_matter.2.2.2]
  decide

open Analysis.Semiotics Analysis.Semiotics.Example in
theorem intention : (∃! f, Factors Plan.trace (cues ∘ Plan.trace) f) ∧
    ¬ ∃! f, Factors Plan.trace Plan.intention f :=
  contrast _ _ _ (x := announcement) (y := procession) (by decide +kernel) (by decide +kernel)

open Musiclib.Sound.Identification in
theorem spectrum (s : Source) (a : Frequency) :
    (∃! f, Factors heard (fun t ↦ a ∈ heard t) f) ∧ ¬ ∃! f, Factors heard Source.pitch f := by
  obtain ⟨t, h, lt⟩ := octave_ambiguity s
  exact contrast heard (fun u ↦ a ∈ u) Source.pitch h
    (fun e ↦ lt.ne (congrArg Subtype.val e.symm))

def orbit (A : Finset PitchClass12) := Set.range fun k : PitchClass12 ↦ A.image (· + k)

theorem sets : (∃! f, Factors orbit Finset.card f) ∧
    ¬ ∃! f, Factors orbit (fun A ↦ (0 : PitchClass12) ∈ A) f := by
  rw [unique_factor_iff, unique_factor_iff]
  constructor
  · intro A B e
    have h : B ∈ orbit A := by rw [e]; exact ⟨0, by simp⟩
    obtain ⟨k, rfl⟩ := h
    exact (Finset.card_image_of_injective A (show Function.Injective (· + k) from
      fun _ _ h ↦ add_right_cancel h)).symm
  · intro h
    have e : orbit {0} = orbit {1} := by
      ext S
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k - 1, by simp [add_comm]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨1 + k, by simp⟩
    exact absurd ((h _ _ e).mp (by simp)) (by decide)

end Musiclib.Syntax.Bridges.Recovery
