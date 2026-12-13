import Math.Rhythm.Bjorklund
import Math.Rhythm.StandardPeriods

namespace Musiclib.Math.Rhythm
open Musiclib.Math.Tuning.Scale Vuza Finset

variable {n k : ℕ}

def slots (s : Cyclic k n) : Finset (ZMod n) :=
  (range k).image (fun i ↦ (s.pitch i : ZMod n))

theorem slots_card (s : Cyclic k n) : (slots s).card = k := by
  have sep (i j : ℕ) (h : i < j) (b : j < k) (e : (s.pitch i : ZMod n) = s.pitch j) : False := by
    have lower := s.increasing h
    have upper := s.increasing (show j < i + k by omega)
    rw [s.period] at upper
    have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp e
    have := Int.le_of_dvd (sub_pos.mpr lower) dv
    omega
  rw [slots, card_image_of_injOn, card_range]
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun lt ↦ sep _ _ lt (mem_range.mp hi) eq.symm)
    (le_of_not_gt fun lt ↦ sep _ _ lt (mem_range.mp hj) eq)

theorem slots_mem (s : Cyclic k n) (i : ℕ) : (s.pitch i : ZMod n) ∈ slots s := by
  have per : Function.Periodic (fun j ↦ (s.pitch j : ZMod n)) k := by
    intro j
    simp [s.period]
  exact mem_image.mpr ⟨i % k, mem_range.mpr (Nat.mod_lt _ s.positive), per.map_mod_nat i⟩

private theorem stride (s : Cyclic k n) (me : MaximallyEven s) (i : ℕ) :
    s.pitch (i + k / n.gcd k) = s.pitch i + ↑(n / n.gcd k) := by
  let g := n.gcd k
  let r := k / g
  let d := n / g
  have ng : d * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have kg : r * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have rp : 0 < r := by
    by_contra! hn
    have hk := s.positive
    rw [Nat.eq_zero_of_le_zero hn, zero_mul] at kg
    omega
  have eq : r * n = d * k := by
    calc
      r * n = r * (d * g) := congrArg (r * ·) ng.symm
      _ = d * (r * g) := by ring
      _ = d * k := congrArg (d * ·) kg
  have e : (r : ℤ) * n = (d : ℤ) * k := by exact_mod_cast eq
  have kp : (0 : ℤ) < k := by exact_mod_cast s.positive
  change s.pitch (i + r) = s.pitch i + d
  rcases (show r ≤ k from Nat.div_le_self ..).eq_or_lt with h | h
  · rw [h, s.period]
    rw [h, mul_comm (k : ℤ)] at e
    rw [mul_right_cancel₀ kp.ne' e]
  · obtain ⟨lo, hi⟩ := span_bounds s me rp h i
    rw [e] at lo hi
    have l := (mul_lt_mul_iff_left₀ kp).mp lo
    have u := (mul_lt_mul_iff_left₀ kp).mp hi
    unfold span at l u
    omega

theorem shift_period (s : Cyclic k n) (me : MaximallyEven s) :
    ((n / n.gcd k : ℕ) : ZMod n) ∈ periods (slots s) := by
  let d : ZMod n := ↑(n / n.gcd k)
  let r := k / n.gcd k
  have eq (i : ℕ) : (s.pitch (i + r) : ZMod n) = (s.pitch i : ZMod n) + d := by
    simp only [r, d, stride s me, Int.cast_add, Int.cast_natCast]
  change ∀ x, x + d ∈ slots s ↔ x ∈ slots s
  intro x
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := mem_image.mp hx
    let j := i + k - r
    have hj : j + r = i + k := Nat.sub_add_cancel (by
      have : r ≤ k := Nat.div_le_self ..
      omega)
    have he := eq j
    rw [hj, s.period, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at he
    have h : x = (s.pitch j : ZMod n) := add_right_cancel (hi.symm.trans he)
    rw [h]
    exact slots_mem s j
  · intro hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [← eq]
    exact slots_mem s _

variable [NeZero n]

theorem period_iff (s : Cyclic k n) (me : MaximallyEven s) (t : ℕ) :
    (t : ZMod n) ∈ periods (slots s) ↔ n / n.gcd k ∣ t := by
  constructor
  · intro ht
    have h := card_smul_period ht
    rw [slots_card, nsmul_eq_mul, mul_comm, ← nsmul_eq_mul] at h
    rw [← ZMod.addOrderOf_coe k (NeZero.ne n), addOrderOf_dvd_iff_nsmul_eq_zero]
    exact h
  · rintro ⟨u, rfl⟩
    simpa only [Nat.cast_mul, mul_comm, nsmul_eq_mul] using
      (periods (slots s)).nsmul_mem (shift_period s me) u

theorem least_period (s : Cyclic k n) (me : MaximallyEven s) :
    IsLeast {t : ℕ | 0 < t ∧ (t : ZMod n) ∈ periods (slots s)} (n / n.gcd k) := by
  have pos : 0 < n / n.gcd k := by
    rw [← ZMod.addOrderOf_coe k (NeZero.ne n)]
    exact addOrderOf_pos _
  exact ⟨⟨pos, shift_period s me⟩, fun t ht ↦ Nat.le_of_dvd ht.1 ((period_iff s me t).mp ht.2)⟩

theorem periods_card (s : Cyclic k n) (me : MaximallyEven s) :
    Nat.card (periods (slots s)) = n.gcd k := by
  let d := n / n.gcd k
  have group_eq : periods (slots s) = AddSubgroup.zmultiples (d : ZMod n) := by
    apply le_antisymm _ (AddSubgroup.zmultiples_le.mpr (shift_period s me))
    intro t ht
    have h := (period_iff s me t.val).mp (by simpa using ht)
    obtain ⟨u, hu⟩ := h
    rw [← ZMod.natCast_zmod_val t, hu, Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _
  have factor : n = n.gcd k * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
  have pos : 0 < d := (least_period s me).1.1
  rw [group_eq, Nat.card_eq_fintype_card, Fintype.card_zmultiples,
    ZMod.addOrderOf_coe d (NeZero.ne n), Nat.gcd_eq_right (show d ∣ n from
      ⟨n.gcd k, factor.trans (mul_comm ..)⟩)]
  exact Nat.div_eq_of_eq_mul_left pos factor

theorem euclidean_periods (hk : 0 < k) (hkn : k ≤ n) :
    ∀ A ∈ [Euclidean.rhythm n k, Bjorklund.sounding n (Bjorklund.word n k)],
      IsLeast {t : ℕ | 0 < t ∧ (t : ZMod n) ∈ periods A} (n / n.gcd k) ∧
        Nat.card (periods A) = n.gcd k := by
  intro A ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨s, hs, eq⟩ : ∃ s : Cyclic k n, MaximallyEven s ∧ A = slots s := by
    rcases ha with rfl | rfl
    · obtain ⟨s, hs, _, eq⟩ := Euclidean.rhythm_maximallyEven hk hkn
      exact ⟨s, hs, eq⟩
    · exact Bjorklund.word_maximallyEven hk hkn
  rw [eq]
  exact ⟨least_period s hs, periods_card s hs⟩

theorem boundary_periods (n : ℕ) [NeZero n] :
    periods (Euclidean.rhythm n 0) = ⊤ ∧ periods (Euclidean.rhythm n n) = ⊤ := by
  rw [Euclidean.empty_rhythm, Euclidean.full_rhythm]
  constructor <;> ext <;> simp [periods]

theorem rhythm_eight :
    IsLeast {t : ℕ | 0 < t ∧ (t : ZMod 8) ∈ periods (Euclidean.rhythm 8 6)} 4 ∧
      Nat.card (periods (Euclidean.rhythm 8 6)) = 2 :=
  euclidean_periods (n := 8) (k := 6) (by decide) (by decide) _ (by simp)

end Musiclib.Math.Rhythm
