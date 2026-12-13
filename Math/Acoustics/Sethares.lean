import Math.Acoustics.Roughness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # 分音重合与局部极小值

在带宽随频率变化的模型中令 `b₁ = 1, b₂ = 2, s₁ = s₂ = 1, d* = k`。
将每个分音对的单侧导数除以 k 后取极限。重合处留下异号左右斜率，
其余项指数衰减。借助有限求和可对同一音色同时给出多个严格极小值。
-/

noncomputable section
open Musiclib.Core Filter Set Topology Real
namespace Musiclib.Acoustics

/-- 正参数 k 越大，峰附近的频带越窄。-/
def narrow (k : ℝ) : Band :=
  ⟨1, 2, 1, 1, if 0 < k then k else 1, by norm_num, by norm_num,
   by norm_num, by norm_num, by split <;> first | assumption | norm_num⟩

def StrictMinimum (f : ℝ → ℝ) (r : ℝ) := ∀ᶠ x in 𝓝[≠] r, f r < f x

private def side (right : Bool) (r : ℝ) := if right then Ioi r else Iio r

private def sep (p q : Partial) (r : ℝ) :=
  |r * q.1.val - p.1.val| / (min p.1.val (r * q.1.val) + 1)

private def rate (p q : Partial) (r : ℝ) (right : Bool) : ℝ :=
  if p.1.val < r * q.1.val ∨ (p.1.val = r * q.1.val ∧ right = true) then
    q.1.val / (p.1.val + 1)
  else -q.1.val * (p.1.val + 1) / (r * q.1.val + 1)^2

private theorem sep_deriv (p q : Partial) {r : ℝ} (hr : 0 < r) (d : Bool) :
    HasDerivWithinAt (sep p q) (rate p q r d) (side d r) r := by
  have hq := q.1.2
  have hp := p.1.2
  have H := (hasDerivAt_id' r).mul_const q.1.val
  unfold rate
  split
  next h =>
    have le := h.elim le_of_lt (fun h ↦ h.1.le)
    have ev : ∀ᶠ x in 𝓝[side d r] r, p.1.val ≤ x * q.1.val := by
      rcases h with h | ⟨h,rfl⟩
      · exact eventually_nhdsWithin_of_eventually_nhds <|
          (H.continuousAt.eventually (le_mem_nhds h))
      · filter_upwards [self_mem_nhdsWithin] with x hx using
          h.le.trans (mul_le_mul_of_nonneg_right (le_of_lt hx) hq.le)
    have eq (x : ℝ) (hx : p.1.val ≤ x * q.1.val) :
        sep p q x = (x * q.1.val - p.1.val) / (p.1.val + 1) := by
      simp [sep, min_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx)]
    apply HasDerivWithinAt.congr_of_eventuallyEq _ (ev.mono eq) (eq r le)
    simpa using ((H.sub_const p.1.val).div_const (p.1.val + 1)).hasDerivWithinAt
  next h =>
    have le : r * q.1.val ≤ p.1.val := le_of_not_gt fun h' ↦ h (.inl h')
    have ev : ∀ᶠ x in 𝓝[side d r] r, x * q.1.val ≤ p.1.val := by
      rcases le.eq_or_lt with he | hl
      · have hd : d = false := by cases d <;> simp_all
        subst d
        filter_upwards [self_mem_nhdsWithin] with x hx using
          (mul_le_mul_of_nonneg_right (le_of_lt hx) hq.le).trans le
      · exact eventually_nhdsWithin_of_eventually_nhds <|
          (H.continuousAt.eventually (ge_mem_nhds hl))
    have eq (x : ℝ) (hx : x * q.1.val ≤ p.1.val) :
        sep p q x = (p.1.val - x * q.1.val) / (x * q.1.val + 1) := by
      simp [sep, min_eq_right hx, abs_sub_comm (x * q.1.val),
        abs_of_nonneg (sub_nonneg.mpr hx)]
    apply HasDerivWithinAt.congr_of_eventuallyEq _ (ev.mono eq) (eq r le)
    have hden : r * q.1.val + 1 ≠ 0 := by positivity
    exact (((H.const_sub p.1.val).div (H.add_const 1) hden).hasDerivWithinAt).congr_deriv
      (by ring)

private def term (p q : Partial) (r : ℝ) (d : Bool) (k : ℝ) : ℝ :=
  p.2.val * q.2.val * rate p q r d *
    (2 * exp (-(2 * sep p q r) * k) - exp (-(sep p q r) * k))

def crossCurve (B : Band) (S T : Spectrum) (r : ℝ) : ℝ :=
  ∑ p ∈ S.partials, ∑ q ∈ T.partials, kernel B p.1.val (r * q.1.val) p.2.val q.2.val

theorem crossCurve_total (B : Band) (S T : Spectrum) (r : Frequency) :
    crossCurve B S T r.val = total B S (scale r T) := by
  unfold total scale crossCurve
  simp only [Finset.sum_map]
  rfl

private def velocity (S T : Spectrum) (r : ℝ) (d : Bool) (k : ℝ) : ℝ :=
  ∑ p ∈ S.partials, ∑ q ∈ T.partials, term p q r d k

private theorem velocity_deriv (S T : Spectrum) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (d : Bool) :
    HasDerivWithinAt (crossCurve (narrow k) S T) (k * velocity S T r d k) (side d r) r := by
  unfold crossCurve velocity
  simp only [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro p _
  apply HasDerivWithinAt.fun_sum
  intro q _
  have hd := sep_deriv p q hr d
  have eq (x : ℝ) : kernel (narrow k) p.1.val (x * q.1.val) p.2.val q.2.val =
      p.2.val * q.2.val * (exp (-k * sep p q x) - exp (-(2*k) * sep p q x)) := by
    simp only [kernel, gap, narrow, ite_eq_left hk, sep, one_mul]
    congr 3 <;> ring
  simp_rw [eq]
  have H := (hd.const_mul (-k)).exp.sub (hd.const_mul (-(2*k))).exp
  apply (H.const_mul (p.2.val * q.2.val)).congr_deriv
  unfold term
  ring_nf

private theorem expVanish {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℝ ↦ exp (-a * k)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))

private def cusp (p q : Partial) (r : ℝ) : ℝ :=
  if p.1.val = r * q.1.val then p.2.val * q.2.val * (q.1.val / (p.1.val + 1)) else 0

private theorem term_limit (p q : Partial) {r : ℝ} (hr : 0 < r) (d : Bool) :
    Tendsto (term p q r d) atTop (𝓝 ((if d then 1 else -1) * cusp p q r)) := by
  have hp := p.1.2
  have hq := q.1.2
  by_cases h : p.1.val = r * q.1.val
  · have hz : sep p q r = 0 := by simp [sep, h]
    have he : term p q r d = fun _ ↦ (if d then 1 else -1) * cusp p q r := by
      funext k
      have hn : r * q.1.val + 1 ≠ 0 := by positivity
      cases d <;> simp [term, hz, rate, cusp, h] <;> field_simp <;> ring
    rw [he]
    exact tendsto_const_nhds
  · have hp' : 0 < sep p q r := by
      unfold sep
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))) (by positivity)
    have h' := (((expVanish (mul_pos (by norm_num : (0:ℝ) < 2) hp')).const_mul 2).sub
      (expVanish hp')).const_mul (p.2.val * q.2.val * rate p q r d)
    unfold term
    simpa [cusp, h] using h'

private theorem right_up {f : ℝ → ℝ} {r v : ℝ} (h : HasDerivWithinAt f v (Ioi r) r)
    (hv : 0 < v) : ∀ᶠ x in 𝓝[>] r, f r < f x := by
  have H := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl r)).mp h
  filter_upwards [H.eventually_const_lt hv, self_mem_nhdsWithin] with x hs hx
  rw [slope_def_field] at hs
  rw [lt_div_iff₀ (sub_pos.mpr hx), zero_mul] at hs
  exact sub_pos.mp hs

private theorem left_up {f : ℝ → ℝ} {r v : ℝ} (h : HasDerivWithinAt f v (Iio r) r)
    (hv : v < 0) : ∀ᶠ x in 𝓝[<] r, f r < f x := by
  have H := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r from lt_irrefl r)).mp h
  filter_upwards [H.eventually_lt_const hv, self_mem_nhdsWithin] with x hs hx
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hx), zero_mul] at hs
  exact sub_pos.mp hs

def alignmentWeight (S T : Spectrum) (r : ℝ) : ℝ :=
  ∑ a ∈ S.partials, ∑ b ∈ T.partials, cusp a b r

theorem cross_derivatives (S T : Spectrum) {r : ℝ} (hr : 0 < r)
    (h : ∃ p ∈ S.partials, ∃ q ∈ T.partials, p.1.val = r * q.1.val) :
    ∀ᶠ k in atTop, ∃ u v : ℝ,
      HasDerivWithinAt (crossCurve (narrow k) S T) u (Iio r) r ∧
      HasDerivWithinAt (crossCurve (narrow k) S T) v (Ioi r) r ∧
      u < -(k * (alignmentWeight S T r / 2)) ∧ 0 < k * (alignmentWeight S T r / 2) ∧
      k * (alignmentWeight S T r / 2) < v := by
  obtain ⟨p,hp,q,hq,e⟩ := h
  let C := ∑ a ∈ S.partials, ∑ b ∈ T.partials, cusp a b r
  have nn (a b : Partial) : 0 ≤ cusp a b r := by
    have := a.2.2
    have := b.2.2
    have := b.1.2
    have := a.1.2
    unfold cusp
    split <;> positivity
  have pos : 0 < C := by
    apply Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ nn a b)
    refine ⟨p,hp, Finset.sum_pos' (fun b _ ↦ nn p b) ⟨q,hq,?_⟩⟩
    rw [cusp, ite_eq_left e]
    exact mul_pos (mul_pos p.2.2 q.2.2) (div_pos q.1.2 (add_pos p.1.2 one_pos))
  have lim (d : Bool) : Tendsto (velocity S T r d) atTop (𝓝 ((if d then 1 else -1) * C)) := by
    unfold velocity C
    simp only [Finset.mul_sum]
    exact tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ term_limit a b hr d
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (lim true).eventually_const_lt (show C / 2 < _ by simp; linarith),
    (lim false).eventually_lt_const (show _ < -(C / 2) by simp; linarith)] with k hk h₁ h₂
  refine ⟨_, _, velocity_deriv S T hr hk false, velocity_deriv S T hr hk true, ?_,
    mul_pos hk (half_pos pos), mul_lt_mul_of_pos_left h₁ hk⟩
  rw [← mul_neg]
  exact mul_lt_mul_of_pos_left h₂ hk

theorem cross_alignment_minimum (S T : Spectrum) {r : ℝ} (hr : 0 < r)
    (h : ∃ p ∈ S.partials, ∃ q ∈ T.partials, p.1.val = r * q.1.val) :
    ∀ᶠ k in atTop, StrictMinimum (crossCurve (narrow k) S T) r := by
  filter_upwards [cross_derivatives S T hr h] with k hk
  obtain ⟨u, v, hu, hv, lo, pos, hi⟩ := hk
  rw [StrictMinimum, ← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨left_up hu (lo.trans (neg_neg_of_pos pos)), right_up hv (pos.trans hi)⟩

theorem alignment_minimum (S : Spectrum) {r : ℝ} (hr : 0 < r)
    (h : ∃ p ∈ S.partials, ∃ q ∈ S.partials, p.1.val = r * q.1.val) :
    ∀ᶠ k in atTop, StrictMinimum (curve (narrow k) S) r :=
  cross_alignment_minimum S S hr h

theorem stretched_partial_minimum {n : ℕ} (f : Frequency) (γ : ℝ) (a : Fin (n+1) → Amplitude)
    (i : Fin (n+1)) :
    ∀ᶠ k in atTop, StrictMinimum (curve (narrow k) (stretchedSpectrum f γ a))
      (((i.val : ℝ) + 1) ^ γ) := by
  apply alignment_minimum _ (Real.rpow_pos_of_pos (by positivity) _)
  unfold stretchedSpectrum
  exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
    _, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, by simp⟩

theorem stretched_octave_minimum {n : ℕ} (f : Frequency) (γ : ℝ) (a : Fin (n+2) → Amplitude) :
    ∀ᶠ k in atTop, StrictMinimum (curve (narrow k) (stretchedSpectrum f γ a)) (2 ^ γ) := by
  simpa [one_add_one_eq_two] using stretched_partial_minimum f γ a ⟨1, by omega⟩

/-- 第四分音与基音的频比恰为 2，普通八度与伪八度可以同时极小。-/
theorem stretched_both_octaves (f : Frequency) (a : Fin 4 → Amplitude) :
    ∀ᶠ k in atTop, let D := curve (narrow k) (stretchedSpectrum f (1/2) a)
      StrictMinimum D (Real.sqrt 2) ∧ StrictMinimum D 2 := by
  have fourth := stretched_partial_minimum f (1/2) a ⟨3, by decide⟩
  have h : (4 : ℝ) ^ (1/2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  apply Filter.Eventually.and
  · rw [Real.sqrt_eq_rpow]
    exact stretched_octave_minimum f _ a
  · norm_num [h] at fourth
    exact Filter.eventually_atTop.2 fourth

theorem harmonic_ratio_minimum {n : ℕ} (f : Frequency) (a : Fin (n+1) → Amplitude)
    (i j : Fin (n+1)) :
    ∀ᶠ k in atTop, StrictMinimum (curve (narrow k) (harmonicSpectrum f a))
      (((i.val : ℝ)+1)/(j.val+1)) := by
  apply alignment_minimum _ (by positivity)
  unfold harmonicSpectrum stretchedSpectrum
  exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
    _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, by
      dsimp
      rw [Real.rpow_one, Real.rpow_one, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]⟩

/-- 同一个五分音音色，同时在八度、纯五度、纯大三度处出现严格极小值。-/
theorem harmonic_local_minima (f : Frequency) (a : Fin 5 → Amplitude) :
    ∀ᶠ k in atTop, let D := curve (narrow k) (harmonicSpectrum f a)
      StrictMinimum D 2 ∧ StrictMinimum D (3/2) ∧ StrictMinimum D (5/4) := by
  let S := harmonicSpectrum f a
  have aux (i j : Fin 5) (r : ℝ) (hr : 0 < r) (e : (i.val : ℝ) + 1 = r * (j.val + 1)) :
      ∀ᶠ k in atTop, StrictMinimum (curve (narrow k) S) r := by
    apply alignment_minimum S hr
    unfold S harmonicSpectrum stretchedSpectrum
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, by
        dsimp
        rw [Real.rpow_one, Real.rpow_one, e, mul_assoc]⟩
  exact (aux 1 0 2 (by norm_num) (by norm_num)).and <|
    (aux 2 1 (3/2) (by norm_num) (by norm_num)).and (aux 4 3 (5/4) (by norm_num) (by norm_num))

private def lead (p q : Partial) (m : ℝ) :=
  if sep p q 2 = m then -(p.2.val * q.2.val * rate p q 2 true) else 0

private theorem lead_limit (p q : Partial) {m : ℝ} (hm : 0 < m) (h : m ≤ sep p q 2) :
    Tendsto (fun k ↦ exp (m*k) * term p q 2 true k) atTop (𝓝 (lead p q m)) := by
  let x := sep p q 2
  have h₁ := expVanish (show 0 < 2*x - m by unfold x; linarith)
  have h₂ : Tendsto (fun k : ℝ ↦ exp (-(x-m)*k)) atTop (𝓝 (if x=m then 1 else 0)) := by
    rcases h.eq_or_lt with he | hl
    · simp [x, he]
    · simpa [x, hl.ne'] using expVanish (sub_pos.mpr hl)
  have H := ((h₁.const_mul 2).sub h₂).const_mul (p.2.val * q.2.val * rate p q 2 true)
  have he (k : ℝ) : exp (m*k) * term p q 2 true k =
      p.2.val * q.2.val * rate p q 2 true * (2 * exp (-(2*x-m)*k) - exp (-(x-m)*k)) := by
    rw [show -(2*x-m)*k = m*k + -(2*x)*k by ring,
        show -(x-m)*k = m*k + -x*k by ring, Real.exp_add, Real.exp_add]
    unfold term x
    ring
  simp_rw [he]
  unfold lead
  by_cases he' : x = m <;> simpa [← show x = sep p q 2 from rfl, he'] using H

private theorem octave_down (S : Spectrum) {m : ℝ} (hm : 0 < m)
    (lower : ∀ p ∈ S.partials, ∀ q ∈ S.partials, m ≤ sep p q 2)
    (sign : (∑ p ∈ S.partials, ∑ q ∈ S.partials, lead p q m) < 0) :
    ∀ᶠ k in atTop, ¬ IsLocalMin (curve (narrow k) S) 2 := by
  have lim : Tendsto (fun k ↦ exp (m*k) * velocity S S 2 true k) atTop
      (𝓝 (∑ p ∈ S.partials, ∑ q ∈ S.partials, lead p q m)) := by
    simp only [velocity, Finset.mul_sum]
    exact tendsto_finsetSum _ fun p hp ↦ tendsto_finsetSum _ fun q hq ↦
      lead_limit p q hm (lower p hp q hq)
  filter_upwards [eventually_gt_atTop (0:ℝ), lim.eventually_lt_const sign] with k hk hv
  have hneg : velocity S S 2 true k < 0 := by
    by_contra! h
    exact hv.not_ge (mul_nonneg (exp_pos _).le h)
  have hd := velocity_deriv S S (show (0:ℝ) < 2 by norm_num) hk true
  have H := right_up hd.neg (neg_pos.mpr (mul_neg_of_pos_of_neg hk hneg))
  intro hmin
  obtain ⟨x,hx,hx'⟩ := (H.and (eventually_nhdsWithin_of_eventually_nhds hmin)).exists
  exact (neg_lt_neg_iff.mp hx).not_ge hx'

private def fundamental : Partial := (1,1)
private def fourth : Partial := (⟨4, by norm_num⟩,1)

/-- 一根分音的谐波谱给出反例。单有整数倍频率条件无法推出八度局部极小。-/
theorem single_partial_counterexample :
    ∀ᶠ k in atTop, ¬ IsLocalMin (curve (narrow k)
      (harmonicSpectrum 1 (fun _ : Fin 1 ↦ 1))) 2 := by
  have hs : (harmonicSpectrum 1 (fun _ : Fin 1 ↦ 1)).partials = {fundamental} := by
    ext p
    simp [harmonicSpectrum, stretchedSpectrum, fundamental]
    rfl
  apply octave_down _ (m := 1/2) (by norm_num)
  · norm_num [hs, sep, fundamental]
  · norm_num [hs, lead, sep, rate, fundamental]

/-- `γ = log₂(4) = 2` 的二分音拉伸谱。伪八度为严格极小，普通八度右侧可下降。-/
theorem stretched_spectrum_non_octave :
    ∀ᶠ k in atTop,
      let D := curve (narrow k) (stretchedSpectrum 1 (Real.logb 2 4) (fun _ : Fin 2 ↦ 1))
      StrictMinimum D 4 ∧ ¬ IsLocalMin D 2 := by
  let S := stretchedSpectrum 1 (Real.logb 2 4) (fun _ : Fin 2 ↦ 1)
  have hg : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hs : S.partials = {fundamental, fourth} := by
    ext p
    norm_num [S, hg, stretchedSpectrum, fundamental, fourth, Fin.exists_fin_succ,
      Subtype.ext_iff, Prod.ext_iff, eq_comm, or_and_right]
  apply Filter.Eventually.and
  · apply alignment_minimum S (by norm_num : (0:ℝ) < 4)
    exact ⟨fourth, by simp [hs], fundamental, by simp [hs], by norm_num [fundamental, fourth]⟩
  · apply octave_down S (m := 1/2) (by norm_num)
    · norm_num [hs, sep, fundamental, fourth]
    · have hne : fundamental ≠ fourth := by
        intro h
        have he := congrArg (fun p : Partial ↦ p.1.val) h
        norm_num [fundamental, fourth] at he
      rw [hs, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      norm_num [lead, sep, rate, fundamental, fourth]

private theorem negative_right {S T : Spectrum} {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    (h : velocity S T r true k < 0) : ¬ StrictMinimum (crossCurve (narrow k) S T) r := by
  have hd := velocity_deriv S T hr hk true
  have down := right_up hd.neg (neg_pos.mpr (mul_neg_of_pos_of_neg hk h))
  rw [StrictMinimum, ← nhdsLT_sup_nhdsGT, eventually_sup]
  intro hmin
  obtain ⟨x, hx, hx'⟩ := (down.and hmin.2).exists
  exact (neg_lt_neg_iff.mp hx).not_ge hx'.le

private theorem term_unit_gap (p q : Partial) (r k : ℝ) (h : sep p q r = 1) :
    term p q r true k = p.2.val * q.2.val * rate p q r true *
      ((2 * exp (-k) - 1) * exp (-k)) := by
  rw [term, h, mul_one, show -(2 : ℝ) * k = -k + -k by ring, Real.exp_add, neg_one_mul]
  ring

def referenceTone : Spectrum := ⟨{(1, 1)}, by simp⟩

def reinforcedThird : Spectrum :=
  ⟨{(1, 1), (⟨3, by norm_num⟩, ⟨2, by norm_num⟩)}, by simp⟩

theorem wide_band_counterexample :
    (∃ p ∈ reinforcedThird.partials, ∃ q ∈ referenceTone.partials, p.1.val = 1 * q.1.val) ∧
    0 < log (4 / 3) ∧
    ¬ StrictMinimum (crossCurve (narrow (log (4 / 3))) reinforcedThird referenceTone) 1 := by
  let p : Partial := (⟨3, by norm_num⟩, ⟨2, by norm_num⟩)
  have hk : 0 < log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨⟨fundamental, by simp [reinforcedThird, fundamental], fundamental,
    by simp [referenceTone, fundamental], by simp⟩, hk, negative_right one_pos hk ?_⟩
  have ne : fundamental ≠ p := by
    intro e
    have he := congrArg (fun a : Partial ↦ a.1.val) e
    norm_num [fundamental, p] at he
  change (∑ a ∈ ({fundamental, p} : Finset Partial),
    ∑ b ∈ ({fundamental} : Finset Partial), term a b 1 true (log (4 / 3))) < 0
  rw [Finset.sum_pair ne, Finset.sum_singleton, Finset.sum_singleton,
    term_unit_gap p fundamental 1 _ (by norm_num [sep, p, fundamental]),
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  norm_num [term, rate, sep, p, fundamental]

theorem unaligned_counterexample {k : ℝ} (hk : log 2 < k) :
    (∀ p ∈ referenceTone.partials, ∀ q ∈ referenceTone.partials, p.1.val ≠ 3 * q.1.val) ∧
    ¬ StrictMinimum (crossCurve (narrow k) referenceTone referenceTone) 3 := by
  have pos : 0 < k := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hk
  refine ⟨by norm_num [referenceTone], negative_right (by norm_num) pos ?_⟩
  have h : 2 * exp (-k) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos k)]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mp hk
  change (∑ a ∈ ({fundamental} : Finset Partial),
    ∑ b ∈ ({fundamental} : Finset Partial), term a b 3 true k) < 0
  rw [Finset.sum_singleton, Finset.sum_singleton,
    term_unit_gap fundamental fundamental 3 _ (by norm_num [sep, fundamental])]
  exact mul_neg_of_pos_of_neg (by norm_num [fundamental, rate])
    (mul_neg_of_neg_of_pos (sub_neg.mpr h) (Real.exp_pos _))

end Musiclib.Acoustics
