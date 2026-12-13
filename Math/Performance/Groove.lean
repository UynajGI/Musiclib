import Mathlib.Topology.Order.MonotoneContinuity
import Core.Frequency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 摇摆节奏的分段线性同胚

拍内折点由 `a` 移到 `b`，交换二者给出逆映射。用整数部分拼接，覆盖负拍和正拍。
-/

noncomputable section
namespace Musiclib.Performance.Groove

abbrev Point := {u : ℝ // 0 < u ∧ u < 1}

def phase (a b : Point) (x : ℝ) :=
  if x ≤ a.val then b.val / a.val * x else 1 - (1-b.val)/(1-a.val) * (1-x)

@[simp] theorem phase_zero (a b : Point) : phase a b 0 = 0 := by simp [phase, a.2.1.le]
@[simp] theorem phase_one (a b : Point) : phase a b 1 = 1 := by simp [phase, not_le.mpr a.2.2]
@[simp] theorem phase_break (a b : Point) : phase a b a.val = b.val := by
  simp [phase, div_mul_cancel₀ _ a.2.1.ne']

theorem phase_le (a b : Point) {x : ℝ} (h : x ≤ a.val) : phase a b x ≤ b.val := by
  rw [phase, ite_eq_left h]
  exact (mul_le_mul_of_nonneg_left h (div_pos b.2.1 a.2.1).le).trans_eq
    (div_mul_cancel₀ _ a.2.1.ne')

theorem phase_gt (a b : Point) {x : ℝ} (h : a.val < x) : b.val < phase a b x := by
  rw [phase, ite_eq_right h.not_ge]
  have hp := sub_pos.mpr a.2.2
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_left h 1) (div_pos (sub_pos.mpr b.2.2) hp)
  rw [div_mul_cancel₀ _ hp.ne'] at hh
  linarith

theorem phase_strict (a b : Point) : StrictMono (phase a b) := by
  intro x y h
  by_cases hy : y ≤ a.val
  · simp only [phase, ite_eq_left hy, ite_eq_left (h.le.trans hy)]
    exact mul_lt_mul_of_pos_left h (div_pos b.2.1 a.2.1)
  by_cases hx : x ≤ a.val
  · exact (phase_le a b hx).trans_lt (phase_gt a b (lt_of_not_ge hy))
  simp only [phase, ite_eq_right hy, ite_eq_right hx]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_left h 1)
    (div_pos (sub_pos.mpr b.2.2) (sub_pos.mpr a.2.2))) _

theorem phase_inverse (a b : Point) (x : ℝ) : phase b a (phase a b x) = x := by
  by_cases h : x ≤ a.val
  · rw [phase, ite_eq_left (phase_le a b h), phase, ite_eq_left h]
    field_simp [a.2.1.ne',b.2.1.ne']
  · rw [phase, ite_eq_right (phase_gt a b (lt_of_not_ge h)).not_ge, phase, ite_eq_right h]
    field_simp [(sub_pos.mpr a.2.2).ne',(sub_pos.mpr b.2.2).ne']
    ring

def warp (a b : Point) (t : ℝ) := (⌊t⌋ : ℝ) + phase a b (t-⌊t⌋)

theorem floor_warp (a b : Point) (t : ℝ) : ⌊warp a b t⌋ = ⌊t⌋ := by
  have h₁ := (phase_strict a b).monotone (sub_nonneg.mpr (Int.floor_le t))
  have h₂ := phase_strict a b (show t - (⌊t⌋ : ℝ) < 1 by linarith [Int.lt_floor_add_one t])
  rw [phase_zero] at h₁
  rw [phase_one] at h₂
  rw [Int.floor_eq_iff, warp]
  constructor <;> linarith

theorem warp_inverse (a b : Point) (t : ℝ) : warp b a (warp a b t) = t := by
  rw [warp, floor_warp, warp, add_sub_cancel_left, phase_inverse]
  ring

theorem phase_comp (a b c : Point) (x : ℝ) : phase b c (phase a b x) = phase a c x := by
  by_cases h : x ≤ a.val
  · rw [phase, ite_eq_left (phase_le a b h), phase, ite_eq_left h, phase, ite_eq_left h]
    field_simp [a.2.1.ne', b.2.1.ne']
  · rw [phase, ite_eq_right (phase_gt a b (lt_of_not_ge h)).not_ge, phase, ite_eq_right h,
      phase, ite_eq_right h]
    field_simp [(sub_pos.mpr a.2.2).ne', (sub_pos.mpr b.2.2).ne']
    ring

theorem warp_comp (a b c : Point) : warp b c ∘ warp a b = warp a c := by
  funext t
  rw [Function.comp_apply, warp, floor_warp, warp, add_sub_cancel_left, phase_comp]
  rfl

theorem warp_strict (a b : Point) : StrictMono (warp a b) := by
  intro x y h
  rcases (Int.floor_mono h.le).eq_or_lt with he|hl
  · unfold warp
    rw [he]
    exact add_lt_add_right (phase_strict _ _ (sub_lt_sub_right h _)) _
  · have h' : ⌊warp a b x⌋ < ⌊warp a b y⌋ := by simpa only [floor_warp] using hl
    exact lt_of_not_ge (fun hge ↦ h'.not_ge (Int.floor_mono hge))

def straight : Point := ⟨1/2,by norm_num⟩
abbrev Ratio := {r : ℝ // 1 ≤ r ∧ r ≤ 3}

def splitPoint (r : Ratio) : Point :=
  ⟨r.val/(r.val+1),by
    have hr : 0 < r.val := zero_lt_one.trans_le r.2.1
    exact ⟨div_pos hr (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩⟩

def swing (r : Ratio) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ (warp_strict straight (splitPoint r))
    (fun y ↦ ⟨_, warp_inverse (splitPoint r) straight y⟩)).toHomeomorph

theorem swing_beat (r : Ratio) (i : ℤ) : swing r i = i := by
  change warp straight (splitPoint r) i = _
  simp [warp]

theorem swing_bar (r : Ratio) (bar beats : ℤ) : swing r (↑bar * ↑beats) = ↑bar * ↑beats := by
  simpa using swing_beat r (bar*beats)

def triplet : Ratio := ⟨2,by norm_num⟩

theorem triplet_offbeat : swing triplet (1/2) = 2/3 := by
  change warp straight (splitPoint triplet) (1/2) = _
  have h : ⌊(1:ℝ)/2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  norm_num [warp,h,phase,straight,splitPoint,triplet]

end Musiclib.Performance.Groove
