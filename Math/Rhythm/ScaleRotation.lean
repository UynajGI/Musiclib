import Math.Tuning.Modes

namespace Musiclib.Math.Rhythm
open Tuning.Scale Tuning.Modes Finset

variable {n k : ℕ}

theorem normal_shift (A B : Finset (ZMod n)) (t : ZMod n) :
    normal A t = B ↔ A = B.image (· + t) := by
  constructor
  · rintro rfl
    rw [normal, image_image, Function.comp_def]
    simp
  · rintro rfl
    rw [normal, image_image, Function.comp_def]
    simp

theorem mode_floor (s : Cyclic k n) (i : ℕ) (h : ∀ r < k, span s i r = floorPitch k n r) :
    mode s i = Euclidean.rhythm n k := by
  rw [mode_spans, Euclidean.rhythm]
  apply image_congr
  intro r hr
  have lt := mem_range.mp hr
  change (span s i r : ZMod n) = (Euclidean.onset n k r : ZMod n)
  rw [h r lt, ← Euclidean.onset_floorPitch n k r lt.le, Int.cast_natCast]

theorem scale_rotation (s : Cyclic k n) (h : MaximallyEven s) :
    ∃ j < k, mode s j = Euclidean.rhythm n k ∧
      slots s = (Euclidean.rhythm n k).image (· + (s.pitch j : ZMod n)) := by
  obtain ⟨j, hj, form⟩ := normalForm s h
  have eq := mode_floor s j form
  exact ⟨j, hj, eq, (normal_shift _ _ _).mp eq⟩

theorem maximallyEven_iff_rotation (s : Cyclic k n) :
    MaximallyEven s ↔ ∃ t : ZMod n, slots s = (Euclidean.rhythm n k).image (· + t) := by
  constructor
  · intro h
    obtain ⟨j, _, _, eq⟩ := scale_rotation s h
    exact ⟨s.pitch j, eq⟩
  · rintro ⟨t, eq⟩
    let y := mechanical k n s.positive (size_le s) 0
    have form (r : ℕ) : span y 0 r = floorPitch k n r := by
      simp [y, mechanical, span, floorPitch]
    have norm := mode_floor y 0 (fun r _ ↦ form r)
    have zero : 0 ∈ Euclidean.rhythm n k := by
      rw [← norm, mode, mem_normal, zero_add]
      exact slots_mem y 0
    have mem : t ∈ slots s := by
      rw [eq]
      exact mem_image.mpr ⟨0, zero, zero_add t⟩
    obtain ⟨j, hj, e⟩ := mem_image.mp mem
    have same : mode s j = mode y 0 := by
      rw [norm, mode, e]
      exact (normal_shift _ _ _).mpr eq
    refine (maximallyEven_iff_normalForm s).mpr ⟨j, mem_range.mp hj, fun r _ ↦ ?_⟩
    rw [(mode_eq_between _ _ _ _).mp same, form]

theorem common_rotation (s y : Cyclic k n) (hs : MaximallyEven s) (hy : MaximallyEven y) :
    ∃ t : ZMod n, slots s = (slots y).image (· + t) := by
  obtain ⟨a, ha⟩ := (maximallyEven_iff_rotation s).mp hs
  obtain ⟨b, hb⟩ := (maximallyEven_iff_rotation y).mp hy
  refine ⟨a - b, ?_⟩
  rw [ha, hb, image_image, Function.comp_def]
  exact image_congr fun x _ ↦ by abel

theorem bjorklund_rotations [NeZero n] (s : Cyclic k n) (h : MaximallyEven s) :
    ∀ w ∈ [Bjorklund.word n k, (Bjorklund.word n k).reverse],
      ∃ t : ZMod n, slots s = (Bjorklund.sounding n w).image (· + t) := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨y, hy, eq⟩ : ∃ y : Cyclic k n, MaximallyEven y ∧ Bjorklund.sounding n w = slots y := by
    rcases hw with rfl | rfl
    · exact Bjorklund.word_maximallyEven s.positive (size_le s)
    · exact Bjorklund.reverse_word_maximallyEven s.positive (size_le s)
  rw [eq]
  exact common_rotation s y h hy

theorem rotations_eight :
    Bjorklund.sounding 8 (Bjorklund.word 8 3) = (Euclidean.rhythm 8 3).image (· + 6) ∧
    Bjorklund.sounding 8 (Bjorklund.word 8 3).reverse = (Euclidean.rhythm 8 3).image (· + 7) ∧
    ¬ ∃ t : ZMod 4, slots unequalPair = (Euclidean.rhythm 4 2).image (· + t) := by
  exact ⟨by decide +kernel, by decide +kernel,
    mt (maximallyEven_iff_rotation unequalPair).mpr pair_properties.2.2⟩

end Musiclib.Math.Rhythm
