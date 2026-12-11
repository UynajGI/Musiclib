import Math.Tuning.Scale

/-! # Euclidean quotient/remainder grouping of beats and pulses -/

namespace Musiclib.Math.Rhythm.Euclidean

open Finset Musiclib.Math.Tuning.Scale

/-- The `i`th onset of Bjorklund's grouping, rotated to the lower mechanical phase.
Every gap gets `n/k` slots. The remaining `n%k` slots go to the gaps marked by the
smaller grouping, read backwards. The rank counts the marked gaps before onset `i`. -/
def onset (n k i : ℕ) : ℕ :=
  if _hk : k = 0 then 0 else
    i * (n / k) + ((range (n % k)).filter (fun j ↦ k ≤ i + onset k (n % k) j)).card
termination_by k
decreasing_by all_goals exact Nat.mod_lt _ (Nat.pos_of_ne_zero _hk)

private theorem extras {k r i : ℕ} (hk : 0 < k) (hi : i ≤ k) :
    ((range r).filter (fun j ↦ k ≤ i + j*k/r)).card = i*r/k := by
  by_cases hz : r = 0
  · subst r; simp
  have hr := Nat.pos_of_ne_zero hz
  have hb : i*r/k ≤ r := Nat.div_le_of_le_mul (Nat.mul_le_mul_right r hi)
  have segments : (range r).filter (fun j ↦ k ≤ i+j*k/r) = Ico (r-i*r/k) r := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    have equiv : k ≤ i+j*k/r ↔ r-i*r/k ≤ j := by
      calc
        _ ↔ k-i ≤ j*k/r := by omega
        _ ↔ (k-i)*r ≤ j*k := Nat.le_div_iff_mul_le hr
        _ ↔ (r-j)*k ≤ i*r := by rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm r k]; omega
        _ ↔ r-j ≤ i*r/k := (Nat.le_div_iff_mul_le hk).symm
        _ ↔ _ := by rw [Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add, Nat.add_comm]
    rw [equiv, and_comm]
  rw [segments, Nat.card_Ico, Nat.sub_sub_self hb]

/-- The recursive grouping puts every indexed onset at its lower mechanical position. -/
theorem onset_eq (n k i : ℕ) (hi : i ≤ k) : onset n k i = i*n/k := by
  induction k using Nat.strong_induction_on generalizing n i with
  | h k ih =>
    by_cases hz : k = 0
    · subst k; simp [onset]
    have hk := Nat.pos_of_ne_zero hz
    rw [onset, dite_eq_right hz]
    have eq : (range (n%k)).filter (fun j ↦ k ≤ i+onset k (n%k) j) =
        (range (n%k)).filter (fun j ↦ k ≤ i+j*k/(n%k)) := by
      apply filter_congr
      intro j hj
      rw [ih (n%k) (Nat.mod_lt n hk) k j (Nat.le_of_lt (mem_range.mp hj))]
    rw [eq, extras hk hi]
    have decompose : i*n = i*(n%k) + k*(i*(n/k)) := by
      conv_lhs => rw [← Nat.mod_add_div n k]
      ring
    rw [decompose, Nat.add_mul_div_left _ _ hk, Nat.add_comm]

/-- Set of pulses in the `n`-slot cycle; zero pulses give silence. -/
def rhythm (n k : ℕ) : Finset (ZMod n) := (range k).image (fun i ↦ (onset n k i : ZMod n))

theorem empty_rhythm (n : ℕ) : rhythm n 0 = ∅ := by simp [rhythm]

theorem onset_floorPitch (n k i : ℕ) (hi : i ≤ k) : (onset n k i : ℤ) = floorPitch k n i := by
  rw [onset_eq n k i hi]; unfold floorPitch; norm_cast

/-- An increasing maximally even lift whose first circuit consists exactly of the computed pulses. -/
theorem rhythm_maximallyEven {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ∃ s : Cyclic k n, MaximallyEven s ∧ (∀ i < k, s.pitch i = (onset n k i : ℤ)) ∧
      rhythm n k = (range k).image (fun i ↦ (s.pitch i : ZMod n)) := by
  refine ⟨mechanical k n hk hkn 0, mechanical_me hk hkn 0, ?_, ?_⟩
  · intro i hi; simpa [mechanical] using (onset_floorPitch n k i hi.le).symm
  · apply image_congr
    intro i hi
    simpa [mechanical] using congrArg (fun z : ℤ => (z : ZMod n)) (onset_floorPitch n k i (mem_range.mp hi).le)

theorem full_rhythm {n : ℕ} [NeZero n] : rhythm n n = univ := by
  have hn := NeZero.pos n
  ext x
  simp only [rhythm, mem_image, mem_range, mem_univ, iff_true]
  refine ⟨x.val, x.val_lt, ?_⟩
  rw [onset_eq n n x.val x.val_lt.le, Nat.mul_div_cancel _ hn, ZMod.natCast_zmod_val]

end Musiclib.Math.Rhythm.Euclidean
