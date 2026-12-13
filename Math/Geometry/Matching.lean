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

theorem minDist_iff_hall (x y : Voicing n ∞) {r : ℝ} (hr : 0 ≤ r) :
    minDist x y ≤ r ↔
    ∀ s : Finset (Fin n), s.card ≤ (s.biUnion (reachable x y r)).card := by
  rw [← bounded_iff_hall]
  constructor
  · intro h
    exact ⟨matching x y, fun i ↦ (PiLp.dist_apply_le x (reorder (matching x y) y) i).trans h⟩
  · rintro ⟨e, he⟩
    refine (minDist_le x y e).trans ?_
    rw [PiLp.dist_eq_iSup]
    cases isEmpty_or_nonempty (Fin n)
    · simpa using hr
    · exact ciSup_le he

theorem unison_tritone (r : ℝ) :
    let x : Voicing 2 ∞ := WithLp.toLp ∞ (fun _ ↦ 0)
    let y : Voicing 2 ∞ := WithLp.toLp ∞ (fun i ↦
      if i = 0 then 0 else ((6 : ℝ) : AddCircle (12 : ℝ)))
    (∀ s : Finset (Fin 2), s.card ≤ (s.biUnion (reachable x y r)).card) ↔ 6 ≤ r := by
  intro x y
  have d : dist (0 : AddCircle (12 : ℝ)) ((6 : ℝ) : AddCircle (12 : ℝ)) = 6 := by
    rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff 12 (x := 6) (by norm_num)).mpr
      (by norm_num)]
    norm_num
  rw [← bounded_iff_hall, repeated_source x y r 0 (fun _ ↦ rfl)]
  constructor
  · intro h
    exact d.symm.le.trans (h 1)
  · intro h j
    change dist (0 : AddCircle (12 : ℝ))
      (if j = 0 then 0 else ((6 : ℝ) : AddCircle (12 : ℝ))) ≤ r
    split
    · rw [dist_self]
      exact le_trans (by norm_num) h
    · exact d.le.trans h

end
end Musiclib.Math.Geometry.VoiceLeading
