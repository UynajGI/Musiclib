import Math.Tuning.EqualTemperament
import Core.Time
import Mathlib.Data.Fin.VecNotation

/-! # 三分损益、新法密率、旋宫及板眼

以黄钟管长为 1。管长与频率互为倒数，每步按八度归并。二十八调只建模七宫位与
四种调式的组合，名称转换用宫音到调式主音的偏移表示。
-/

namespace Musiclib.Global.Chinese
open Musiclib.Math.Tuning Musiclib.Core

/-- 损一或益一。-/
def pipeStep (x : Ratio) : Ratio :=
  if 3/4 < x.val then ⟨2/3*x.val, by have := x.2; positivity⟩
  else ⟨4/3*x.val, by have := x.2; positivity⟩

def pipe : ℕ → Ratio
  | 0 => 1
  | n+1 => pipeStep (pipe n)

def jingfang (i : Fin 60) := (pipe i.val)⁻¹

theorem reciprocal_step (x : Ratio) :
    (pipeStep x).val⁻¹ = if 3/4 < x.val then 3/2*x.val⁻¹ else 3/4*x.val⁻¹ := by
  unfold pipeStep
  split <;> simp only [mul_inv] <;> ring

/-- 频率序列为纯五度幂除去若干八度。-/
theorem pythagorean (n : ℕ) : ∃ m : ℕ, (pipe n).val⁻¹ = (3/2)^n / 2^m := by
  induction n with
  | zero => exact ⟨0, by norm_num [pipe]⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    rw [pipe, reciprocal_step, hm, pow_succ]
    split
    · exact ⟨m, by ring⟩
    · exact ⟨m+1, by rw [pow_succ]; ring⟩

theorem jingfang_distinct : Function.Injective jingfang := by
  intro i j h
  obtain ⟨a,ha⟩ := pythagorean i.val
  obtain ⟨b,hb⟩ := pythagorean j.val
  have he : (pipe i.val).val⁻¹ = (pipe j.val).val⁻¹ := congrArg Subtype.val h
  rw [ha, hb, div_pow, div_pow] at he
  have eq : (3:ℚ) ^ ((i.val:ℤ) - j.val) = 2 ^ (((i.val+a:ℕ):ℤ) - (j.val+b:ℕ)) := by
    rw [zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]
    simp only [zpow_natCast, pow_add]
    field_simp at he ⊢
    linarith
  exact Fin.ext (by have := (three_two_independent _ _ eq).1; omega)

theorem zhonglu_comma : (pipe 12).val⁻¹ = pythagoreanComma.val ∧ (pipe 12).val⁻¹ ≠ 1 := by
  decide +kernel

noncomputable def semitone : ℝ := 2 ^ ((1:ℝ)/12)

def zhu25 : ℚ := 1059463094359295264561825 / 10^24

theorem zhu25_bound : 0 < semitone - zhu25 ∧ semitone - zhu25 < 1/10^24 := by
  have h : semitone ^ 12 = 2 := by
    unfold semitone
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hp : 0 < semitone := Real.rpow_pos_of_pos (by norm_num) _
  have lo : (zhu25:ℝ)^12 < 2 := by norm_num [zhu25]
  have hi : (2:ℝ) < ((zhu25:ℝ) + 1/10^24)^12 := by norm_num [zhu25]
  constructor
  · by_contra! H
    exact lo.not_ge (h ▸ pow_le_pow_left₀ hp.le (sub_nonpos.mp H) 12)
  · by_contra! H
    have h' : (zhu25:ℝ) + 1/10^24 ≤ semitone := by linarith
    have := pow_le_pow_left₀ (by norm_num [zhu25]) h' 12
    linarith

abbrev Mode (n : ℕ) := PitchClass12 × Fin n

def rotate {n : ℕ} (t : PitchClass12) (m : Mode n) : Mode n := (t+m.1,m.2)

@[instance_reducible] def transpose (n : ℕ) : AddAction PitchClass12 (Mode n) where
  vadd := rotate
  zero_vadd m := by change rotate 0 m = m; simp [rotate]
  add_vadd t u m := by
    change rotate (t+u) m = rotate t (rotate u m)
    simp [rotate, add_assoc]

def pentatonic : Fin 5 → PitchClass12 := ![0,2,4,7,9]
def heptatonic : Fin 7 → PitchClass12 := ![0,2,4,5,7,9,11]

/-- 之调以宫音记名，为调以所用调式主音记名。-/
def rename {n : ℕ} (offset : Fin n → PitchClass12) : Mode n ≃ Mode n where
  toFun m := (m.1 + offset m.2,m.2)
  invFun m := (m.1 - offset m.2,m.2)
  left_inv m := by simp
  right_inv m := by simp

theorem rename_transpose {n : ℕ} (offset : Fin n → PitchClass12) (t : PitchClass12) (m : Mode n) :
    rename offset (rotate t m) = rotate t (rename offset m) := by
  simp [rename, rotate, add_assoc]

abbrev YanYue := Fin 7 × Fin 4

theorem counts : Fintype.card (Mode 5) = 60 ∧ Fintype.card (Mode 7) = 84 ∧
    Fintype.card YanYue = 28 := by simp [Mode, YanYue, PitchClass12, PitchClass, ZMod.card]

inductive Mark where | ban | yan | free
  deriving DecidableEq

def banYan (eyes : ℕ) := Mark.ban :: List.replicate eyes Mark.yan

def sanban (beats : List Duration) := beats.map fun t ↦ (Mark.free,t)

abbrev Fits (pattern : List Mark) (beats : List (Mark × Duration)) :=
  beats.map Prod.fst = pattern ∧ ∀ b ∈ beats, 0 < b.2

theorem patterns : Fits (banYan 1) [(.ban,2),(.yan,1)] ∧
    Fits (banYan 3) [(.ban,2),(.yan,1),(.yan,2),(.yan,1)] ∧
    Fits [.free,.free] (sanban [2,3]) := by decide +kernel

end Musiclib.Global.Chinese
