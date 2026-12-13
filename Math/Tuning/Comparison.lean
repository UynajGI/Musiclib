import Math.Tuning.FiveLimit
import Math.Tuning.Scale
import Mathlib.Tactic.IntervalCases

namespace Musiclib.Math.Tuning

variable {k n : ℕ}

def forward [NeZero n] (a g : ZMod n) (i j : Fin k) :=
  (generated a g k j - generated a g k i).val

theorem forward_eq [NeZero n] (a g : ZMod n) (i j : Fin k) :
    forward a g i j = (j.val • g - i.val • g).val := by
  simp [forward, generated]

theorem cyclic_neighbor [NeZero n] (a g : ZMod n) (hk : 2 ≤ k)
    (bound : k ≤ n / Nat.gcd g.val n) (i : Fin k) :
    ∃! j : Fin k, 0 < forward a g i j ∧ ∀ l : Fin k, l ≠ i → forward a g i j ≤ forward a g i l := by
  let rest := Finset.univ.erase i
  have mem (j : Fin k) : j ∈ rest ↔ j ≠ i := by simp [rest]
  have existsOther : rest.Nonempty := by
    by_cases h : i.val = 0
    · refine ⟨⟨1, hk⟩, (mem _).mpr ?_⟩
      intro eq
      have h1 : 1 = i.val := congrArg Fin.val eq
      omega
    · refine ⟨⟨0, by omega⟩, (mem _).mpr ?_⟩
      intro eq
      exact h (congrArg Fin.val eq.symm)
  have inj := (generated_injective a g k).mpr bound
  obtain ⟨j, hj, small⟩ := rest.exists_min_image (forward a g i) existsOther
  have pos : 0 < forward a g i j := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (mem j).mp hj (inj (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)))
  refine ⟨j, ⟨pos, fun l hl ↦ small l ((mem l).mpr hl)⟩, ?_⟩
  rintro l ⟨hl, least⟩
  have ne : l ≠ i := by rintro rfl; simp [forward] at hl
  have eq := le_antisymm (least j ((mem j).mp hj)) (small l ((mem l).mpr ne))
  exact inj (sub_left_inj.mp (ZMod.val_injective n eq))

namespace Scale

private theorem rise (s : Cyclic k n) (i r : ℕ) : s.pitch i + r ≤ s.pitch (i + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := s.increasing (show i + r < i + (r + 1) by omega)
    omega

theorem size_le (s : Cyclic k n) : k ≤ n := by
  have h := rise s 0 k
  rw [s.period] at h
  omega

theorem span_range (s : Cyclic k n) (i r : ℕ) (hr : r ≤ k) :
    ↑r ≤ span s i r ∧ span s i r ≤ (n : ℤ) - k + r := by
  have h := rise s i r
  have ht := rise s (i+r) (k-r)
  rw [show i + r + (k - r) = i + k by omega, s.period] at ht
  unfold span
  omega

theorem dense_even (s : Cyclic k n) (h : n ≤ k + 1) : MaximallyEven s := by
  intro r _ hr i j
  have u := (span_range s i r hr.le).2
  have l := (span_range s j r hr.le).1
  omega

theorem full_wellFormed (s : Cyclic k k) : WellFormed s := by
  refine ⟨0, 1, by simp, 1, fun t ht ↦ ?_⟩
  obtain ⟨l, u⟩ := span_range s 0 t ht.le
  unfold span at l u
  have h : s.pitch (0 + t * 1) = s.pitch 0 + t := by rw [mul_one]; omega
  rw [h]
  simp [nsmul_eq_mul]

theorem two_wellFormed (s : Cyclic 2 n) : WellFormed s := by
  refine ⟨0, 1, by decide, (s.pitch 1 : ZMod n) - s.pitch 0, fun t ht ↦ ?_⟩
  interval_cases t <;> simp

theorem small_wellFormed (s : Cyclic k n) (hk : 2 ≤ k) (hn : n < 6) (h : MaximallyEven s) :
    WellFormed s := by
  have b := size_le s
  by_cases full : k = n
  · subst n
    exact full_wellFormed s
  by_cases two : k = 2
  · subst k
    exact two_wellFormed s
  apply wellFormed_of_coprime s hk _ h
  have low : 3 ≤ k := by omega
  have high : k ≤ 4 := by omega
  interval_cases k <;> interval_cases n <;> first | omega | decide

def unequalPair : Cyclic 2 4 where
  positive := by decide
  pitch i := (i : ℤ) + 2 * ((i : ℤ) / 2)
  increasing := by intro i j h; dsimp only; omega
  period := by intro i; omega

theorem pair_properties :
    WellFormed unequalPair ∧ Myhill unequalPair ∧ ¬ MaximallyEven unequalPair := by
  refine ⟨two_wellFormed _, ?_, ?_⟩
  · intro r hr hb
    obtain rfl : r = 1 := by omega
    refine ⟨1, 3, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, fun i ↦ ?_⟩
    simp only [span, unequalPair, Nat.cast_add, Nat.cast_one]
    omega
  · exact fun h ↦ (by decide : ¬ span unequalPair 1 1 ≤ span unequalPair 0 1 + 1)
      (h 1 (by decide) (by decide) 1 0)

theorem filled_pair :
    let s := mechanical 2 2 (by decide) (by decide) 0
    MaximallyEven s ∧ WellFormed s ∧ ¬ Myhill s := by
  dsimp only
  have h := mechanical_me (k := 2) (N := 2) (by decide) (by decide) 0
  exact ⟨h, full_wellFormed _, fun hh ↦
    (by decide : ¬ Nat.Coprime 2 2) ((myhill_iff_coprime _ (by decide) h).mp hh)⟩

def fourSix := mechanical 4 6 (by decide) (by decide) 0

theorem four_six : MaximallyEven fourSix ∧ ¬ Myhill fourSix ∧ ¬ WellFormed fourSix := by
  have me : MaximallyEven fourSix := mechanical_me _ _ _
  refine ⟨me, fun h ↦ (by decide : ¬ Nat.Coprime 4 6)
    ((myhill_iff_coprime _ (by decide) me).mp h), ?_⟩
  rintro ⟨j, d, co, g, h⟩
  let f (i : ℕ) := (fourSix.pitch i : ZMod 6)
  have per : Function.Periodic f 4 := by
    intro i
    unfold f
    rw [fourSix.period, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have eq : f (j + 2 * d) + f j = f (j + d) + f (j + d) := by
    have a := h 1 (by decide)
    rw [one_mul, one_smul] at a
    unfold f
    rw [h 2 (by decide), a, two_smul]
    abel
  have no : ∀ x y : Fin 4, y.val.Coprime 4 →
      f (x.val + 2 * y.val) + f x.val ≠ f (x.val + y.val) + f (x.val + y.val) := by
    unfold f
    decide +kernel
  have hc : (d % 4).Coprime 4 := by
    change (d % 4).gcd 4 = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact co
  apply no ⟨j % 4, by omega⟩ ⟨d % 4, by omega⟩ hc
  have mod (a b : ℕ) (e : a % 4 = b % 4) : f a = f b := by
    rw [← per.map_mod_nat a, e, per.map_mod_nat]
  dsimp only
  rw [mod (j % 4 + 2 * (d % 4)) (j + 2 * d) (by omega), per.map_mod_nat,
    mod (j % 4 + d % 4) (j + d) (by omega)]
  exact eq

end Scale
end Musiclib.Math.Tuning
