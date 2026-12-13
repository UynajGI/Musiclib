import Math.Tuning.Comparison

namespace Musiclib.Math.Tuning.Scale
open Finset

variable {k n m : ℕ}

def Rescaled (s : Cyclic k n) (y : Cyclic k m) (a δ : ℤ) :=
  ∀ i r, span s i r = (r : ℤ)*a + δ*(span y i r - r)

theorem reduce_steps (s : Cyclic k n) (a b : ℤ) (lt : a < b)
    (steps : ∀ i, span s i 1 = a ∨ span s i 1 = b) :
    ∃ m : ℕ, ∃ y : Cyclic k m, Rescaled s y a (b-a) ∧ ∀ i, span y i 1 = 1 ∨ span y i 1 = 2 := by
  let f (i : ℕ) : ℤ := if span s i 1 = a then 1 else 2
  let y (i : ℕ) := ∑ j ∈ range i, f j
  have succ (i : ℕ) : y (i+1) = y i + f i := sum_range_succ f i
  have inc : StrictMono y := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [succ]
    unfold f
    split <;> omega
  have rel (i r : ℕ) : span s i r = (r : ℤ)*a + (b-a)*(y (i+r) - y i - r) := by
    induction r with
    | zero => simp [span]
    | succ r ih =>
      have add : span s i (r+1) = span s i r + span s (i+r) 1 := by
        simp only [span, ← Nat.add_assoc]
        abel
      rw [add, ih, ← Nat.add_assoc, succ, Nat.cast_succ]
      rcases steps (i+r) with h | h
      · rw [show f (i+r) = 1 from ite_eq_left h, h]
        ring
      · rw [show f (i+r) = 2 by simp [f, h, lt.ne'], h]
        ring
  have zero : y 0 = 0 := by simp [y]
  have nonneg : 0 ≤ y k := zero ▸ inc.monotone (Nat.zero_le k)
  have period (i : ℕ) : y (i+k) = y i + ((y k).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg nonneg]
    have at_i := rel i k
    have at_zero := rel 0 k
    rw [span, s.period] at at_i
    rw [span, s.period, zero, zero_add] at at_zero
    apply mul_left_cancel₀ (sub_ne_zero.mpr lt.ne')
    linarith
  refine ⟨(y k).toNat, ⟨s.positive, y, inc, period⟩, rel, fun i ↦ ?_⟩
  change y (i+1) - y i = 1 ∨ y (i+1) - y i = 2
  rw [succ, add_sub_cancel_left]
  unfold f
  split <;> simp

theorem Rescaled.myhill {s : Cyclic k n} {y : Cyclic k m} {a δ : ℤ} (rel : Rescaled s y a δ)
    (pos : 0 < δ) (hm : Myhill s) : Myhill y := by
  intro r hr rb
  obtain ⟨u, v, lt, ⟨i, hi⟩, ⟨j, hj⟩, all⟩ := hm r hr rb
  have order : span y i r < span y j r := by
    apply (mul_lt_mul_iff_right₀ pos).mp
    linarith only [hi, hj, lt, rel i r, rel j r]
  have eq (p q : ℕ) (h : span s p r = span s q r) : span y p r = span y q r := by
    rw [rel p r, rel q r] at h
    exact sub_left_inj.mp (mul_left_cancel₀ pos.ne' (add_left_cancel h))
  refine ⟨span y i r, span y j r, order, ⟨i, rfl⟩, ⟨j, rfl⟩, ?_⟩
  intro t
  exact (all t).imp (fun e ↦ eq t i (e.trans hi.symm)) (fun e ↦ eq t j (e.trans hj.symm))

theorem myhill_reduced_even (y : Cyclic k m) (hm : Myhill y)
    (steps : ∀ i, span y i 1 = 1 ∨ span y i 1 = 2) : MaximallyEven y := by
  intro r hr rb i j
  obtain ⟨u, v, lt, ⟨p, hp⟩, ⟨q, hq⟩, all⟩ := hm r hr rb
  have bound : v ≤ u+1 := by
    by_contra! gap
    have const (t : ℕ) : span y t r = span y 0 r := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have diff : span y (t+1) r - span y t r = span y (t+r) 1 - span y t 1 := by
          simp only [span, show t+1+r = t+r+1 by omega]
          abel
        have := steps t
        have := steps (t+r)
        have := all t
        have := all (t+1)
        omega
    rw [const] at hp hq
    omega
  have := all i
  have := all j
  omega

theorem Rescaled.wellFormed {s : Cyclic k n} {y : Cyclic k m} {a δ : ℤ}
    (rel : Rescaled s y a δ) (hk : 2 ≤ k) (hm : Myhill y) (he : MaximallyEven y) :
    WellFormed s := by
  obtain ⟨j, d, co, g, gen⟩ := integer_generator y hk ((myhill_iff_coprime y hk he).mp hm) he
  refine wellFormed_of_generator s (j := j) co (d*a + δ*(g-d)) (fun t ht ↦ ?_)
  rw [rel j (t*d), gen t ht, Nat.cast_mul]
  ring

theorem wellFormed_of_myhill (s : Cyclic k n) (hk : 2 ≤ k) (hm : Myhill s) : WellFormed s := by
  obtain ⟨a, b, lt, _, _, all⟩ := hm 1 (by decide) hk
  obtain ⟨m, y, rel, steps⟩ := reduce_steps s a b lt all
  have hy := rel.myhill (sub_pos.mpr lt) hm
  exact rel.wellFormed hk hy (myhill_reduced_even y hy steps)

def threeSix : Cyclic 3 6 where
  positive := by decide
  pitch i := (i : ℤ) + 3 * ((i : ℤ) / 3)
  increasing := by intro i j h; dsimp only; omega
  period := by intro i; omega

theorem noncoprime_myhill :
    (Myhill unequalPair ∧ WellFormed unequalPair ∧ ¬ Nat.Coprime 2 4) ∧
    (Myhill threeSix ∧ WellFormed threeSix ∧ ¬ MaximallyEven threeSix ∧ ¬ Nat.Coprime 3 6) ∧
    span threeSix 0 1 = 1 ∧ span threeSix 1 1 = 1 ∧ span threeSix 2 1 = 4 := by
  have h : Myhill threeSix := by
    intro r hr rb
    interval_cases r
    · refine ⟨1, 4, by decide, ⟨0, by decide⟩, ⟨2, by decide⟩, fun i ↦ ?_⟩
      simp only [span, threeSix, Nat.cast_add, Nat.cast_one]
      omega
    · refine ⟨2, 5, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, fun i ↦ ?_⟩
      simp only [span, threeSix, Nat.cast_add, Nat.cast_ofNat]
      omega
  have ne : ¬ Nat.Coprime 3 6 := by decide
  exact ⟨⟨pair_properties.2.1, pair_properties.1, by decide⟩,
    ⟨h, wellFormed_of_myhill _ (by decide) h,
      fun he ↦ ne ((myhill_iff_coprime _ (by decide) he).mp h), ne⟩, by decide⟩

end Musiclib.Math.Tuning.Scale
