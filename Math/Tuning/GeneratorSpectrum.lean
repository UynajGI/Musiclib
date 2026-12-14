import Math.Tuning.CyclicEmbedding

namespace Musiclib.Math.Tuning.Scale

variable {k n : ℕ} (s : Cyclic k n)

def UniformSteps := ∀ i, span s i 1 = span s 0 1

theorem uniform_wellFormed (hu : UniformSteps s) : WellFormed s := by
  refine (wellFormed_iff_links s).mpr ⟨0, 1, by simp, (span s 0 1 : ZMod n), ?_⟩
  intro t _
  rw [← hu t, span]
  simp <;> abel

theorem not_uniform (hk : 2 ≤ k) (hc : k.Coprime n) : ¬ UniformSteps s := by
  intro h
  have sum := sum_span s 0 1
  unfold UniformSteps at h
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_one, one_mul] at sum
  have dvd : k ∣ n := by
    have e : (k : ℤ) ∣ n := ⟨span s 0 1, sum.symm⟩
    exact_mod_cast e
  have eq := hc.gcd_eq_one
  rw [Nat.gcd_eq_left dvd] at eq
  omega

section Chain

variable [NeZero k] [NeZero n]

def point (i : ZMod k) : ZMod n := s.pitch i.val

theorem point_cast (i : ℕ) : point s i = (s.pitch i : ZMod n) := by
  have h : Projects (point s) 0 s := by
    apply projects_of_period
    intro t
    simp [point, ZMod.val_natCast_of_lt t.isLt]
  simpa using (h i).symm

theorem interval_at (i r : ℕ) (hr : r < k) :
    span s i r = (delta (point s i) (point s ((i : ZMod k) + r)) : ℤ) := by
  have h : Projects (point s) 0 s := fun j ↦ by simpa using (point_cast s j).symm
  simpa using (projected_span (point s) 0 s h i r hr).symm

theorem generator_cases (hk : 2 ≤ k) {j d : ℕ} (hd : d.Coprime k) (g : ZMod n)
    (chain : ∀ t < k, (s.pitch (j+t*d) : ZMod n) = (s.pitch j : ZMod n) + t • g)
    (r : ℕ) (hr : 0 < r) (hrk : r < k) :
    ∃ a b : ℤ, (a = b ↔ k • g = 0) ∧ (∃ i, span s i r = a) ∧ (∃ i, span s i r = b) ∧
      ∀ i, span s i r = a ∨ span s i r = b := by
  obtain ⟨q, _, hq⟩ := Nat.exists_mul_mod_eq_one_of_coprime hd hk
  have inverse : (d : ZMod k) * q = 1 := by
    apply ZMod.val_injective k
    rw [← Nat.cast_mul, ZMod.val_natCast, hq]
    simpa using (ZMod.val_natCast_of_lt (show 1 < k from hk)).symm
  have cover (x : ZMod k) : ∃ t : ℕ, t < k ∧ (t : ZMod k) * d = x := by
    refine ⟨(x*q).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (q : ZMod k), inverse, mul_one]
  obtain ⟨u, hu, eu⟩ := cover r
  have up : 0 < u := by
    by_contra! hz
    obtain rfl : u = 0 := by omega
    have e : (r : ZMod k) = 0 := by simpa using eu.symm
    have := (ZMod.val_eq_zero _).mpr e
    rw [ZMod.val_natCast_of_lt hrk] at this
    omega
  have eval (t : ℕ) (ht : t < k) :
      point s ((j : ZMod k) + (t : ZMod k)*d) = (s.pitch j : ZMod n) + t • g := by
    rw [← Nat.cast_mul, ← Nat.cast_add, point_cast, chain t ht]
  let a : ℤ := (u • g).val
  let b : ℤ := (u • g - k • g).val
  have at_index (i t : ℕ) (ht : t < k) (hi : (i : ZMod k) = j + (t : ZMod k)*d) :
      span s i r = if t+u < k then a else b := by
    rw [interval_at s i r hrk, delta, hi, eval t ht, ← eu, add_assoc,
      ← add_mul, ← Nat.cast_add]
    split_ifs with h
    · rw [eval _ h, add_smul, show (s.pitch j : ZMod n) + (t • g + u • g) -
        (s.pitch j + t • g) = u • g by abel]
    · have cast : ((t+u : ℕ) : ZMod k) = ↑(t+u-k : ℕ) := by
        have e := congrArg (fun z : ℕ ↦ (z : ZMod k)) (Nat.sub_add_cancel (le_of_not_gt h))
        simpa using e.symm
      have diff : (t+u-k) • g = t • g + u • g - k • g := by
        rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel (le_of_not_gt h), add_smul]
      rw [cast, eval _ (by omega), diff, show (s.pitch j : ZMod n) + (t • g + u • g - k • g) -
        (s.pitch j + t • g) = u • g - k • g by abel]
  refine ⟨a, b, ?_, ⟨j, ?_⟩, ⟨j + (k-u)*d, ?_⟩, ?_⟩
  · constructor
    · intro e
      have eq : (u • g).val = (u • g - k • g).val := Int.ofNat_inj.mp e
      have ez := ZMod.val_injective n eq
      calc
        k • g = u • g - (u • g - k • g) := by abel
        _ = 0 := by rw [← ez, sub_self]
    · intro e
      simp [a, b, e]
  · rw [at_index j 0 (by omega) (by simp), if_pos (by omega)]
  · rw [at_index _ (k-u) (by omega) (by rw [Nat.cast_add, Nat.cast_mul]), if_neg (by omega)]
  · intro i
    obtain ⟨t, ht, e⟩ := cover ((i : ZMod k) - j)
    rw [at_index i t ht (by rw [e]; abel)]
    split <;> simp

end Chain

theorem wellFormed_iff_uniform_or_myhill (hk : 2 ≤ k) :
    WellFormed s ↔ UniformSteps s ∨ Myhill s := by
  refine ⟨?_, fun h ↦ h.elim (uniform_wellFormed s) (wellFormed_of_myhill s hk)⟩
  rintro ⟨j,d,hd,g,h⟩
  letI : NeZero k := ⟨by omega⟩
  letI : NeZero n := ⟨by have := size_le s; omega⟩
  by_cases z : k • g = 0
  · left
    obtain ⟨a,b,eq,_,_,ha⟩ := generator_cases s hk hd g h 1 (by decide) hk
    have e := eq.mpr z
    intro i
    have := ha i
    have := ha 0
    omega
  right
  intro r hr hkr
  obtain ⟨a,b,eq,ha,hb,all⟩ := generator_cases s hk hd g h r hr hkr
  rcases lt_or_gt_of_ne (mt eq.mp z) with e | e
  · exact ⟨a,b,e,ha,hb,all⟩
  · exact ⟨b,a,e,hb,ha,fun i ↦ (all i).symm⟩

theorem myhill_of_wellFormed_coprime (hk : 2 ≤ k) (hw : WellFormed s) (hc : k.Coprime n) :
    Myhill s := ((wellFormed_iff_uniform_or_myhill s hk).mp hw).resolve_left (not_uniform s hk hc)

end Musiclib.Math.Tuning.Scale
