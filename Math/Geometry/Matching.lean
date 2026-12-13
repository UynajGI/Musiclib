import Math.Geometry.VoiceLeading
import Mathlib.Combinatorics.Hall.Finite

namespace Musiclib.Math.Geometry.VoiceLeading
noncomputable section
open scoped ENNReal

variable {n : ℕ} {p : ℝ≥0∞}

def reachable (x y : Voicing n p) (r : ℝ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ dist (x i) (y j) ≤ r

theorem bounded_iff_hall (x y : Voicing n p) (r : ℝ) :
    (∃ e : Equiv.Perm (Fin n), ∀ i, dist (x i) (reorder e y i) ≤ r) ↔
    ∀ s : Finset (Fin n), s.card ≤ (s.biUnion (reachable x y r)).card := by
  rw [Finset.all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e, e.injective, fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i⟩⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun i ↦ (Finset.mem_filter.mp (h i)).2⟩

theorem obstruction_iff (x y : Voicing n p) (r : ℝ) :
    (∀ e : Equiv.Perm (Fin n), ∃ i, r < dist (x i) (reorder e y i)) ↔
    ∃ s : Finset (Fin n), (s.biUnion (reachable x y r)).card < s.card := by
  simpa only [not_exists, not_forall, not_le] using not_congr (bounded_iff_hall x y r)

theorem repeated_source (x y : Voicing n p) (r : ℝ) (note : AddCircle (12 : ℝ))
    (hx : ∀ i, x i = note) :
    (∃ e : Equiv.Perm (Fin n), ∀ i, dist (x i) (reorder e y i) ≤ r) ↔
    ∀ j, dist note (y j) ≤ r := by
  constructor
  · rintro ⟨e, h⟩ j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [← hx i]
    exact h i
  · intro h
    exact ⟨Equiv.refl _, fun i ↦ by rw [hx]; exact h i⟩

end
end Musiclib.Math.Geometry.VoiceLeading
