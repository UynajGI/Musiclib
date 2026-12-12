import Core.Frequency
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # 分音、临界频带和两个音色的总粗糙度

频率和振幅均为正数。核的四个形状参数和带宽分子可以独立选择。
`curve` 在实数轴上写成有限和以便求导，物理含义由 `curve_eq_total` 在正比值上给出。
-/

noncomputable section
open Musiclib.Core
namespace Musiclib.Acoustics

abbrev Amplitude := { a : ℝ // 0 < a }
abbrev Partial := Frequency × Amplitude

structure Spectrum where
  partials : Finset Partial
  nonempty : partials.Nonempty

structure Band where
  b₁ : ℝ
  b₂ : ℝ
  s₁ : ℝ
  s₂ : ℝ
  peak : ℝ
  bpos : 0 < b₁
  ordered : b₁ < b₂
  slope : 0 ≤ s₁
  intercept : 0 < s₂
  peak_pos : 0 < peak

/-- 以 1 起算的分音。`γ = 1` 给出自然泛音列。-/
def stretchedSpectrum {n : ℕ} (f : Frequency) (γ : ℝ) (a : Fin (n+1) → Amplitude) :
    Spectrum := by
  classical
  let part (i : Fin (n+1)) : Partial :=
    (⟨((i.val : ℝ) + 1) ^ γ * f.val, mul_pos (Real.rpow_pos_of_pos (by positivity) _) f.2⟩, a i)
  exact ⟨Finset.univ.image part, ⟨part 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩⟩

def harmonicSpectrum {n : ℕ} (f : Frequency) (a : Fin (n+1) → Amplitude) : Spectrum :=
  stretchedSpectrum f 1 a

def scale (r : Frequency) (S : Spectrum) : Spectrum :=
  let e : Partial ↪ Partial := ⟨fun p ↦ (r * p.1, p.2), by
    rintro ⟨p,a⟩ ⟨q,b⟩ h
    simpa using h⟩
  ⟨S.partials.map e, S.nonempty.map⟩

def gap (B : Band) (f g : ℝ) : ℝ := B.peak / (B.s₁ * min f g + B.s₂) * |g - f|

def kernel (B : Band) (f g a b : ℝ) : ℝ :=
  a * b * (Real.exp (-B.b₁ * gap B f g) - Real.exp (-B.b₂ * gap B f g))

def roughness (B : Band) (p q : Partial) : ℝ := kernel B p.1.val q.1.val p.2.val q.2.val

theorem roughness_nonneg (B : Band) (p q : Partial) : 0 ≤ roughness B p q := by
  apply mul_nonneg (mul_nonneg p.2.2.le q.2.2.le)
  apply sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg B.ordered.le) _))
  exact mul_nonneg (div_nonneg B.peak_pos.le
    (add_nonneg (mul_nonneg B.slope (le_min p.1.2.le q.1.2.le)) B.intercept.le)) (abs_nonneg _)

theorem roughness_symm (B : Band) (p q : Partial) : roughness B p q = roughness B q p := by
  unfold roughness kernel gap
  rw [min_comm, abs_sub_comm, mul_comm p.2.val]

@[simp] theorem roughness_unison (B : Band) (p q : Partial) (h : p.1 = q.1) :
    roughness B p q = 0 := by simp [roughness, kernel, gap, h]

def total (B : Band) (S T : Spectrum) : ℝ :=
  ∑ p ∈ S.partials, ∑ q ∈ T.partials, roughness B p q

theorem total_nonneg (B : Band) (S T : Spectrum) : 0 ≤ total B S T :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ roughness_nonneg _ _ _

theorem total_symm (B : Band) (S T : Spectrum) : total B S T = total B T S := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ roughness_symm _ _ _

def curve (B : Band) (S : Spectrum) (r : ℝ) : ℝ :=
  ∑ p ∈ S.partials, ∑ q ∈ S.partials, kernel B p.1.val (r * q.1.val) p.2.val q.2.val

theorem curve_eq_total (B : Band) (S : Spectrum) (r : Frequency) :
    curve B S r.val = total B S (scale r S) := by
  unfold total scale curve
  simp only [Finset.sum_map]
  rfl

end Musiclib.Acoustics
