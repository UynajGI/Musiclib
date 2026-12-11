import Math.Tuning.Scale

/-! # Classification of the maximally even five- and seven-note collections in twelve tones -/

namespace Musiclib.Math.Tuning.Scale

open Musiclib.Core Musiclib.Math.SetTheory
open scoped Pointwise

/-- Forget the starting degree, mode and octave of a cyclic scale. -/
def pitchSet {k : ℕ} (s : Cyclic k 12) : PcSet :=
  (Finset.range k).image (fun i => (s.pitch i : PitchClass12))

private theorem rotate_pitchSet {k : ℕ} (s : Cyclic k 12) {j : ℕ} (hj : j < k) :
    (Finset.range k).image (fun i => (s.pitch (j+i) : PitchClass12)) = pitchSet s := by
  let p (i : ℕ) := (s.pitch i : PitchClass12)
  have per : Function.Periodic p k := by
    intro i
    simp [p, s.period, show (12 : PitchClass12) = 0 by decide]
  have shift : Function.Periodic (fun i => p (j+i)) k := by
    intro i; change p (j+(i+k)) = p (j+i); rw [← Nat.add_assoc]; exact per _
  ext z
  simp only [pitchSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨(j+i)%k, Nat.mod_lt _ s.positive, per.map_mod_nat _⟩
  · rintro ⟨i, _, rfl⟩
    refine ⟨(i+k-j)%k, Nat.mod_lt _ s.positive, ?_⟩
    exact (shift.map_mod_nat _).trans (by change p (j+(i+k-j)) = p i; rw [show j+(i+k-j)=i+k by omega]; exact per _)

/-- A pitch-class collection admitting a maximally even increasing cyclic enumeration. -/
def IsMECollection (k : ℕ) (P : PcSet) := ∃ s : Cyclic k 12, MaximallyEven s ∧ pitchSet s = P

def floorSet (k : ℕ) : PcSet := (Finset.range k).image (fun i => (floorPitch k 12 i : PitchClass12))
def transpositions (P : PcSet) : Finset PcSet := Finset.univ.image (fun t : PitchClass12 => T t • P)
def tiOrbit (P : PcSet) : Finset PcSet := Finset.univ.image (fun g : TI => g • P)

private theorem translated_floor (k : ℕ) (a : ℤ) :
    (Finset.range k).image (fun i => ((a+floorPitch k 12 i : ℤ) : PitchClass12)) = T (a : PitchClass12) • floorSet k := by
  rw [← Finset.image_smul, floorSet, Finset.image_image]
  simp [Function.comp_def, T_smul, add_comm]

/-- For each possible cardinality all maximally even twelve-tone collections form one transposition orbit. -/
theorem collectionClassification {k : ℕ} (hk : 0 < k) (hkN : k ≤ 12) (P : PcSet) :
    IsMECollection k P ↔ P ∈ transpositions (floorSet k) := by
  simp only [transpositions, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, me, rfl⟩
    obtain ⟨j, hj, form⟩ := normalForm s me
    refine ⟨(s.pitch j : PitchClass12), ?_⟩
    rw [← translated_floor, ← rotate_pitchSet s hj]
    apply Finset.image_congr
    intro i hi
    have h := form i (Finset.mem_range.mp hi)
    unfold span at h
    exact congrArg (fun x : ℤ => (x : PitchClass12)) (by omega)
  · rintro ⟨a, rfl⟩
    refine ⟨mechanical k 12 hk hkN a.val, mechanical_me hk hkN _, ?_⟩
    simpa [pitchSet, mechanical] using translated_floor k (a.val : ℤ)

def naturalMajor : PcSet := {0, 2, 4, 5, 7, 9, 11}
def majorPentatonic : PcSet := {0, 2, 4, 7, 9}

theorem sevenNoteClassification (P : PcSet) : IsMECollection 7 P ↔ P ∈ transpositions naturalMajor := by
  rw [collectionClassification (by decide) (by decide)]
  rw [show transpositions (floorSet 7) = transpositions naturalMajor by decide +kernel]

theorem fiveNoteClassification (P : PcSet) : IsMECollection 5 P ↔ P ∈ transpositions majorPentatonic := by
  rw [collectionClassification (by decide) (by decide)]
  rw [show floorSet 5 = majorPentatonic by decide +kernel]

/-- Both named collections are inversionally symmetric up to transposition. -/
theorem inversionOrbits : tiOrbit naturalMajor = transpositions naturalMajor ∧
    tiOrbit majorPentatonic = transpositions majorPentatonic := by decide +kernel

end Musiclib.Math.Tuning.Scale
