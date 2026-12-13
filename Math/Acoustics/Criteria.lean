import Math.Acoustics.Sethares
import Math.Sound.Hearing
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid

noncomputable section
open Musiclib.Core Musiclib.Sound Set
namespace Musiclib.Acoustics.Criteria

theorem extrema {I : Set ℝ} (hc : IsCompact I) (hne : I.Nonempty) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) :
    (∃ x ∈ I, IsMinOn f I x) ∧ ∃ x ∈ I, IsMaxOn f I x :=
  ⟨hc.exists_isMinOn hne hf, hc.exists_isMaxOn hne hf⟩

theorem cross_continuous (B : Band) (s t : Spectrum) {I : Set ℝ} (hI : I ⊆ Ioi 0) :
    ContinuousOn (crossCurve B s t) I := by
  unfold crossCurve
  apply continuousOn_finsetSum
  intro p _
  apply continuousOn_finsetSum
  intro q _
  have hd : ContinuousOn (fun r ↦ gap B p.1.val (r * q.1.val)) I := by
    unfold gap
    have nz (r : ℝ) (hr : r ∈ I) : B.s₁ * min p.1.val (r * q.1.val) + B.s₂ ≠ 0 := by
      exact (add_pos_of_nonneg_of_pos (mul_nonneg B.slope
        (le_min p.1.2.le (mul_pos (hI hr) q.1.2).le)) B.intercept).ne'
    exact (continuousOn_const.div₀ (by fun_prop) nz).mul (by fun_prop)
  have term (b : ℝ) : ContinuousOn (fun r ↦ Real.exp (-b * gap B p.1.val (r * q.1.val))) I :=
    (continuousOn_const.mul hd).rexp
  exact continuousOn_const.mul ((term B.b₁).sub (term B.b₂))

def harmonicity (m n : ℕ) (s t : Spectrum) (r : ℝ) : ℝ :=
  ∑ p ∈ s.partials, ∑ q ∈ t.partials, p.2.val * q.2.val *
    Real.exp (-((m * p.1.val - n * (r * q.1.val)) ^ 2))

def tuningError (target : Frequency) (r : ℝ) : ℝ := |Real.log r - Real.log target.val|

theorem finite_optima (B : Band) (s t : Spectrum) (m n : ℕ) (target : Frequency)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∃ r ∈ Icc a b, IsMinOn (crossCurve B s t) (Icc a b) r) ∧
    (∃ r ∈ Icc a b, IsMaxOn (harmonicity m n s t) (Icc a b) r) ∧
    ∃ r ∈ Icc a b, IsMinOn (tuningError target) (Icc a b) r := by
  have pos : Icc a b ⊆ Ioi 0 := fun _ hx ↦ ha.trans_le hx.1
  have hs : IsCompact (Icc a b) := isCompact_Icc
  have ne := nonempty_Icc.mpr hab
  refine ⟨(extrema hs ne (cross_continuous B s t pos)).1, hs.exists_isMaxOn ne ?_,
    hs.exists_isMinOn ne ?_⟩
  · unfold harmonicity
    apply continuousOn_finsetSum
    intro p _
    apply continuousOn_finsetSum
    intro q _
    fun_prop
  · exact ((continuousOn_id.log fun x hx ↦ (show 0 < x from pos hx).ne').sub
      continuousOn_const).abs

theorem tuning_iff (target : Frequency) {I : Set ℝ} (pos : I ⊆ Ioi 0) (h : target.val ∈ I)
    {r : ℝ} (hr : r ∈ I) : IsMinOn (tuningError target) I r ↔ r = target.val := by
  rw [isMinOn_iff]
  constructor
  · intro hm
    have le : |Real.log r - Real.log target.val| ≤ 0 := by
      simpa [tuningError] using hm _ h
    exact Real.log_injOn_pos (pos hr) target.2 (sub_eq_zero.mp (abs_nonpos_iff.mp le))
  · rintro rfl x _
    simp [tuningError]

theorem pure_roughness_iff (B : Band) (p : Partial) {I : Set ℝ} (pos : I ⊆ Ioi 0)
    (one : 1 ∈ I) {r : ℝ} (hr : r ∈ I) :
    IsMinOn (crossCurve B (pureTone p) (pureTone p)) I r ↔ r = 1 := by
  have hz : crossCurve B (pureTone p) (pureTone p) 1 = 0 := by
    simp [crossCurve, pureTone, kernel, gap]
  rw [isMinOn_iff]
  constructor
  · intro h
    by_contra ne
    have hg : 0 < gap B p.1.val (r * p.1.val) := by
      have he : r * p.1.val ≠ p.1.val := fun e ↦
        ne (mul_right_cancel₀ p.1.2.ne' (e.trans (one_mul p.1.val).symm))
      exact mul_pos (div_pos B.peak_pos (add_pos_of_nonneg_of_pos (mul_nonneg B.slope
        (le_min p.1.2.le (mul_pos (pos hr) p.1.2).le)) B.intercept))
        (abs_pos.mpr (sub_ne_zero.mpr he))
    have hp : 0 < crossCurve B (pureTone p) (pureTone p) r := by
      simp only [crossCurve, pureTone, Finset.sum_singleton, kernel]
      exact mul_pos (mul_pos p.2.2 p.2.2) (sub_pos.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right (neg_lt_neg B.ordered) hg)))
    exact hp.not_ge ((h 1 one).trans_eq hz)
  · rintro rfl x hx
    exact hz.le.trans ((total_nonneg B (pureTone p) (scale ⟨x, pos hx⟩ (pureTone p))).trans_eq
      (crossCurve_total B (pureTone p) (pureTone p) ⟨x, pos hx⟩).symm)

theorem pure_harmonicity_iff (p : Partial) (m : ℕ) {n : ℕ} (hn : 0 < n)
    {I : Set ℝ} (target : (m : ℝ) / n ∈ I) (r : ℝ) :
    IsMaxOn (harmonicity m n (pureTone p) (pureTone p)) I r ↔ r = (m : ℝ) / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let H := harmonicity m n (pureTone p) (pureTone p)
  have hmax (x : ℝ) : H x ≤ p.2.val * p.2.val := by
    simp only [H, harmonicity, pureTone, Finset.sum_singleton]
    exact mul_le_of_le_one_right (mul_pos p.2.2 p.2.2).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have heq (x : ℝ) : H x = p.2.val * p.2.val ↔ x = (m : ℝ) / n := by
    simp only [H, harmonicity, pureTone, Finset.sum_singleton]
    rw [mul_eq_left₀ (mul_pos p.2.2 p.2.2).ne', Real.exp_eq_one_iff, neg_eq_zero,
      sq_eq_zero_iff, sub_eq_zero, ← mul_assoc (n : ℝ) x, mul_left_inj' p.1.2.ne',
      eq_div_iff hn'.ne', mul_comm x, eq_comm]
  rw [isMaxOn_iff]
  constructor
  · intro h
    exact (heq r).mp (le_antisymm (hmax r) (((heq _).mpr rfl).symm.le.trans (h _ target)))
  · intro h x _
    exact (hmax x).trans_eq ((heq r).mpr h).symm

def Common (f : Frequency) (r T : ℝ) : Prop :=
  0 < T ∧ ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ T * f.val = n ∧ T * (r * f.val) = m

theorem common_iff (f : Frequency) (r : ℝ) :
    (∃ T, Common f r T) ↔ ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ r = (m : ℝ) / n := by
  constructor
  · rintro ⟨T, _, n, m, hn, hm, hf, he⟩
    refine ⟨n, m, hn, hm, (eq_div_iff (by exact_mod_cast hn.ne')).mpr ?_⟩
    rw [← hf, mul_left_comm, he]
  · rintro ⟨n, m, hn, hm, rfl⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨n / f.val, div_pos hn' f.2, n, m, hn, hm, div_mul_cancel₀ _ f.2.ne', ?_⟩
    rw [mul_left_comm, div_mul_cancel₀ _ f.2.ne', div_mul_cancel₀ _ hn'.ne']

theorem common_bound {f : Frequency} {r T : ℝ} (h : Common f r T) : 1 / f.val ≤ T := by
  obtain ⟨_, n, _, hn, _, hf, _⟩ := h
  rw [div_le_iff₀ f.2, hf]
  exact_mod_cast Nat.succ_le_of_lt hn

def Shortest (f : Frequency) (r : ℝ) : Prop :=
  ∃ T, Common f r T ∧ ∀ u ∈ Icc (1 : ℝ) 2, ∀ t, Common f u t → T ≤ t

theorem shortest_iff (f : Frequency) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    Shortest f r ↔ r = 1 ∨ r = 2 := by
  have hp := one_div_pos.mpr f.2
  have eq := div_mul_cancel₀ (1 : ℝ) f.2.ne'
  have first : Common f 1 (1 / f.val) := by
    exact ⟨hp, 1, 1, by decide, by decide, by simpa using eq, by simpa using eq⟩
  have second : Common f 2 (1 / f.val) := by
    refine ⟨hp, 1, 2, by decide, by decide, by simpa using eq, ?_⟩
    rw [mul_left_comm, eq, mul_one]
    norm_num
  constructor
  · rintro ⟨T, ht, h⟩
    have he := le_antisymm (h 1 (by norm_num) _ first) (common_bound ht)
    subst T
    obtain ⟨_, _, m, _, _, _, hm⟩ := ht
    rw [mul_left_comm, eq, mul_one] at hm
    subst r
    have lo : 1 ≤ m := by exact_mod_cast hr.1
    have hi : m ≤ 2 := by exact_mod_cast hr.2
    rcases (show m = 1 ∨ m = 2 by omega) with h | h <;> norm_num [h]
  · intro h
    exact ⟨1 / f.val, h.elim (fun e ↦ e.symm ▸ first) (fun e ↦ e.symm ▸ second),
      fun _ _ _ hc ↦ common_bound hc⟩

theorem octave_comparison (B : Band) (p : Partial) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    let S := pureTone p
    let I := Icc (1 : ℝ) 2
    (IsMinOn (crossCurve B S S) I r ↔ r = 1) ∧
    (IsMaxOn (harmonicity 2 1 S S) I r ↔ r = 2) ∧
    (IsMinOn (tuningError ⟨3 / 2, by norm_num⟩) I r ↔ r = 3 / 2) ∧
    (Shortest p.1 r ↔ r = 1 ∨ r = 2) := by
  have pos : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun _ h ↦ zero_lt_one.trans_le h.1
  refine ⟨pure_roughness_iff B p pos (by norm_num) hr, ?_,
    tuning_iff ⟨3 / 2, by norm_num⟩ pos (by norm_num) hr, shortest_iff _ hr⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using
    pure_harmonicity_iff p 2 (n := 1) (by decide) (I := Icc 1 2) (by norm_num) r

end Musiclib.Acoustics.Criteria
