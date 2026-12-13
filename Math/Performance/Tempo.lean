import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # 演奏时间与 Rubato

`warp` 把谱面时刻送到演奏时刻。其导数是每单位谱时所用的实际时间，瞬时速度是倒数。
-/

noncomputable section
namespace Musiclib.Performance
open Real Set Filter Topology

structure Tempo where
  warp : ℝ ≃ₜ ℝ
  regular : ContDiff ℝ 1 warp
  positive : ∀ t, 0 < deriv warp t

namespace Tempo

def speed (φ : Tempo) (t : ℝ) := 1 / deriv φ.warp t

theorem strict (φ : Tempo) : StrictMono φ.warp := strictMono_of_deriv_pos φ.positive

theorem inverse_regular (φ : Tempo) : ContDiff ℝ 1 φ.warp.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact φ.warp.toOpenPartialHomeomorph.contDiffAt_symm_deriv
    (φ.positive (φ.warp.symm y)).ne' (mem_univ _)
    ((φ.regular.differentiable one_ne_zero _).hasDerivAt) φ.regular.contDiffAt

/-- 总时值不变时，谱时密度相对常速的有符号积分为零。-/
theorem rubato_conservation (φ : Tempo) {a b : ℝ} (total : φ.warp b - φ.warp a = b - a) :
    (∫ t in a..b, deriv φ.warp t - 1) = 0 := by
  have h (t : ℝ) : HasDerivAt (fun x ↦ φ.warp x - x) (deriv φ.warp t - 1) t :=
    (φ.regular.differentiable one_ne_zero t).hasDerivAt.sub (hasDerivAt_id' t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h t)
    ((φ.regular.continuous_deriv_one.sub continuous_const).intervalIntegrable _ _)]
  linarith

/-- 若区间内部某点的延迟不同于起点，就存在开邻域分别加速和减速。-/
theorem rubato_sections (φ : Tempo) {a b : ℝ} (total : φ.warp b - φ.warp a = b - a)
    (varies : ∃ t ∈ Ioo a b, φ.warp t - t ≠ φ.warp a - a) :
    (∃ x ∈ Ioo a b, ∀ᶠ t in 𝓝 x, t ∈ Ioo a b ∧ 1 < φ.speed t) ∧
    (∃ y ∈ Ioo a b, ∀ᶠ t in 𝓝 y, t ∈ Ioo a b ∧ φ.speed t < 1) := by
  obtain ⟨z,⟨az,zb⟩,v⟩ := varies
  have diff := φ.regular.differentiable one_ne_zero
  obtain ⟨x,hx,dx⟩ := exists_deriv_eq_slope φ.warp az φ.warp.continuous.continuousOn
    diff.differentiableOn
  obtain ⟨y,hy,dy⟩ := exists_deriv_eq_slope φ.warp zb φ.warp.continuous.continuousOn
    diff.differentiableOn
  have xx : x ∈ Ioo a b := ⟨hx.1,hx.2.trans zb⟩
  have yy : y ∈ Ioo a b := ⟨az.trans hy.1,hy.2⟩
  have both : (∃ u ∈ Ioo a b, deriv φ.warp u < 1) ∧ (∃ u ∈ Ioo a b, 1 < deriv φ.warp u) := by
    rcases v.lt_or_gt with h|h
    · exact ⟨⟨x,xx,by rw [dx, div_lt_iff₀ (sub_pos.mpr az)]; linarith⟩,
        ⟨y,yy,by rw [dy, lt_div_iff₀ (sub_pos.mpr zb)]; linarith⟩⟩
    · exact ⟨⟨y,yy,by rw [dy, div_lt_iff₀ (sub_pos.mpr zb)]; linarith⟩,
        ⟨x,xx,by rw [dx, lt_div_iff₀ (sub_pos.mpr az)]; linarith⟩⟩
  obtain ⟨⟨u,hu,du⟩,⟨w,hw,dw⟩⟩ := both
  refine ⟨⟨u,hu,?_⟩,⟨w,hw,?_⟩⟩
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2,
      φ.regular.continuous_deriv_one.continuousAt.eventually (gt_mem_nhds du)] with t ht dt
    exact ⟨ht, (lt_div_iff₀ (φ.positive t)).mpr (by simpa using dt)⟩
  · filter_upwards [Ioo_mem_nhds hw.1 hw.2,
      φ.regular.continuous_deriv_one.continuousAt.eventually (lt_mem_nhds dw)] with t ht dt
    exact ⟨ht, (div_lt_iff₀ (φ.positive t)).mpr (by simpa using dt)⟩

/-- 音频服务使用的平滑拍内形变。-/
def wave (x : ℝ) := x + sin (2*π*x) / (4*π)

theorem wave_slope (x : ℝ) : deriv wave x = 1 + cos (2*π*x) / 2 := by
  have h := hasDerivAt_id' x
  have H := h.add (((h.const_mul (2*π)).sin).div_const (4*π))
  exact (H.congr_deriv (by field_simp [Real.pi_pos.ne']; ring)).deriv

theorem wave_regular : ContDiff ℝ 1 wave := by unfold wave; fun_prop

theorem wave_positive (t : ℝ) : 0 < deriv wave t := by
  rw [wave_slope]
  linarith [Real.neg_one_le_cos (2*π*t)]

theorem wave_surjective : Function.Surjective wave := by
  intro y
  let c := 1 / (4*π)
  have hc : 0 < c := by unfold c; positivity
  have h₁ : wave (y-c) ≤ y := by
    unfold wave
    have : sin (2*π*(y-c)) / (4*π) ≤ c := div_le_div_of_nonneg_right (sin_le_one _) (by positivity)
    linarith
  have h₂ : y ≤ wave (y+c) := by
    have : -c ≤ sin (2*π*(y+c)) / (4*π) := by
      unfold c
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_one_le_sin _) (by positivity)
    unfold wave
    linarith
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show y-c ≤ y+c by linarith)
    wave_regular.continuous.continuousOn (show y ∈ Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨x,hx⟩

def periodic : Tempo :=
  ⟨(StrictMono.orderIsoOfSurjective wave (strictMono_of_deriv_pos wave_positive)
    wave_surjective).toHomeomorph, wave_regular, wave_positive⟩

theorem periodic_example : periodic.warp 1 - periodic.warp 0 = 1 - 0 ∧
    periodic.warp (1/4) - 1/4 ≠ periodic.warp 0 - 0 := by
  change wave 1 - wave 0 = 1 - 0 ∧ wave (1/4) - 1/4 ≠ wave 0 - 0
  unfold wave
  rw [show 2*π*(1/4) = π/2 by ring, Real.sin_pi_div_two]
  simp [Real.pi_pos.ne']

open MeasureTheory

def seconds (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

theorem seconds_join {f : ℝ → ℝ} {a b c : ℝ} (hab : IntervalIntegrable f volume a b)
    (hbc : IntervalIntegrable f volume b c) : seconds f a b + seconds f b c = seconds f a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

theorem seconds_regular {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hm : 0 < m) (lo : ∀ t ∈ Icc a b, m ≤ f t) :
    ContinuousOn (seconds f a) (Icc a b) ∧ StrictMonoOn (seconds f a) (Icc a b) := by
  constructor
  · rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  intro x hx y hy lt
  have ax : IntervalIntegrable f volume a x := by
    apply hi.mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Icc_subset_Icc le_rfl hx.2
  have xy : IntervalIntegrable f volume x y := by
    apply hi.mono_set
    rw [uIcc_of_le lt.le, uIcc_of_le hab]
    exact Icc_subset_Icc hx.1 hy.2
  have lower : (∫ _ in x..y, m) ≤ seconds f x y :=
    intervalIntegral.integral_mono_on lt.le intervalIntegrable_const xy
      (fun t ht ↦ lo t (Icc_subset_Icc hx.1 hy.2 ht))
  rw [intervalIntegral.integral_const, smul_eq_mul] at lower
  rw [← seconds_join ax xy]
  exact lt_add_of_pos_right _ ((mul_pos (sub_pos.mpr lt) hm).trans_le lower)

theorem seconds_inverse {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) (hm : 0 < m) (lo : ∀ t ∈ Icc a b, m ≤ f t)
    (s : ℝ) (hs : s ∈ seconds f a '' Icc a b) :
    ∃! t, t ∈ Icc a b ∧ seconds f a t = s := by
  obtain ⟨x, hx, rfl⟩ := hs
  exact ⟨x, ⟨hx, rfl⟩, fun _ h ↦ (seconds_regular hab hi hm lo).2.injOn h.1 hx h.2⟩

theorem stopped : ¬ InjOn (seconds (fun _ ↦ 0) 0) (Icc 0 1) := by
  intro h
  exact zero_ne_one (α := ℝ) (h (by simp) (by simp) (by simp [seconds]))

def pause (a d t : ℝ) := if t < a then t else t + d

theorem pause_range (a : ℝ) {d : ℝ} (hd : 0 < d) :
    StrictMono (pause a d) ∧ range (pause a d) = Iio a ∪ Ici (a + d) := by
  constructor
  · intro x y h
    unfold pause
    split_ifs <;> linarith
  · ext x
    simp only [mem_range, mem_union, mem_Iio, mem_Ici]
    constructor
    · rintro ⟨t, rfl⟩
      unfold pause
      split
      · exact Or.inl (by assumption)
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact ⟨x, ite_eq_left h⟩
      · exact ⟨x - d, by rw [pause, ite_eq_right (by linarith), sub_add_cancel]⟩

inductive Pieces (f : ℝ → ℝ) : ℝ → ℝ → Prop
  | segment {a b : ℝ} (ordered : a ≤ b) (g : ℝ → ℝ) (smooth : ContinuousOn g (uIcc a b))
      (agrees : EqOn g f (uIoo a b)) : Pieces f a b
  | join {a b c : ℝ} (left : Pieces f a b) (right : Pieces f b c) : Pieces f a c

theorem Pieces.integrable {f : ℝ → ℝ} {a b : ℝ} (h : Pieces f a b) :
    IntervalIntegrable f volume a b := by
  induction h with
  | segment _ _ continuous agrees => exact continuous.intervalIntegrable.congr_uIoo agrees
  | join _ _ l r => exact l.trans r

theorem tempo_change :
    let f : ℝ → ℝ := fun t ↦ if t < 2 then 1 else 1 / 2
    Pieces f 0 4 ∧ seconds f 0 4 = 3 := by
  let f : ℝ → ℝ := fun t ↦ if t < 2 then 1 else 1 / 2
  have left : EqOn (fun _ ↦ 1) f (uIoo 0 2) := by
    rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact fun _ ht ↦ by simp [f, ht.2]
  have right : EqOn (fun _ ↦ 1 / 2) f (uIoo 2 4) := by
    rw [uIoo_of_le (by norm_num : (2 : ℝ) ≤ 4)]
    exact fun _ ht ↦ by simp [f, ht.1.not_gt]
  have a : Pieces f 0 2 := .segment (by norm_num) _ continuousOn_const left
  have b : Pieces f 2 4 := .segment (by norm_num) _ continuousOn_const right
  refine ⟨.join a b, ?_⟩
  change seconds f 0 4 = 3
  rw [← seconds_join a.integrable b.integrable, seconds, seconds,
    ← intervalIntegral.integral_congr_uIoo left, ← intervalIntegral.integral_congr_uIoo right]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

end Tempo
end Musiclib.Performance
