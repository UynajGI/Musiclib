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

theorem octave_ratio (i j : ℕ) (k : ℤ) :
    (pipe i).val⁻¹ / (pipe j).val⁻¹ = 2 ^ k ↔ i = j ∧ k = 0 := by
  have hn := inv_ne_zero (pipe j).property.ne'
  constructor
  · intro h
    obtain ⟨a, ha⟩ := pythagorean i
    obtain ⟨b, hb⟩ := pythagorean j
    have eq : (3 : ℚ) ^ ((i : ℤ) - j) = 2 ^ (k + (((i + a : ℕ) : ℤ) - (j + b : ℕ))) := by
      rw [ha, hb, div_pow, div_pow] at h
      rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]
      simp only [zpow_natCast, pow_add]
      field_simp at h ⊢
      linarith
    have ij : i = j := by have := (three_two_independent _ _ eq).1; omega
    subst i
    rw [div_self hn] at h
    exact ⟨rfl, (three_two_independent 0 k (by simpa using h)).2⟩
  · rintro ⟨hij, hk⟩
    rw [hij, hk, div_self hn, zpow_zero]

theorem octave_equiv_iff (i j : ℕ) :
    (∃ k : ℤ, (pipe i).val⁻¹ / (pipe j).val⁻¹ = 2 ^ k) ↔ i = j := by
  constructor
  · rintro ⟨k, hk⟩
    exact ((octave_ratio i j k).mp hk).1
  · intro eq
    exact ⟨0, (octave_ratio i j 0).mpr ⟨eq, rfl⟩⟩

theorem jingfang_octaves (i j : Fin 60) :
    (∃ k : ℤ, (jingfang i).val / (jingfang j).val = 2 ^ k) ↔ i = j :=
  (octave_equiv_iff i.val j.val).trans Fin.val_injective.eq_iff

theorem jingfang_distinct : Function.Injective jingfang := by
  intro i j h
  apply (jingfang_octaves i j).mp
  exact ⟨0, by rw [h, div_self (jingfang j).property.ne', zpow_zero]⟩

theorem octave_examples :
    (∀ i ∈ [0, 12, 60], ∀ j ∈ [0, 12, 60], ∀ k : ℤ,
      (pipe i).val⁻¹ / (pipe j).val⁻¹ = 2 ^ k ↔ i = j ∧ k = 0) ∧
    ¬ ∃ k : ℤ, (pipe 60).val⁻¹ / (pipe 12).val⁻¹ = 2 ^ k := by
  exact ⟨fun i _ j _ ↦ octave_ratio i j, mt (octave_equiv_iff 60 12).mp (by decide)⟩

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

/-- 《後漢書》卷九十一，六十律按相生次序列名。与 `jingfang` 共用从零起的索引。-/
def jingfangName : Fin 60 → String :=
  !["黄钟","林钟","太蔟","南吕","姑洗","应钟","蕤宾","大吕","夷则","夹钟","无射","中吕",
    "执始","去灭","时息","结躬","变虞","迟内","盛变","分否","解形","开时","闭掩","南中",
    "丙盛","安度","屈齐","归期","路时","未育","离宫","凌阴","去南","族嘉","邻齐","内负",
    "分动","归嘉","随期","未卯","形始","迟时","制时","少出","分积","争南","期保","物应",
    "质末","否与","形晋","夷汗","依行","色育","谦待","未知","白吕","南授","分乌","南事"]

/-- 《新唐書》卷二十二。第二坐标依次列宮、商、角、羽，第一坐标为组内列次。-/
def yanYueName (i : YanYue) : String :=
  ![!["正宮","高宮","中呂宮","道調宮","南呂宮","仙呂宮","黃鍾宮"],
    !["越調","大食調","高大食調","雙調","小食調","歇指調","林鍾商"],
    !["大食角","高大食角","雙角","小食角","歇指角","林鍾角","越角"],
    !["中呂調","正平調","高平調","仙呂調","黃鍾羽","般涉調","高般涉"]] i.2 i.1

theorem name_tables_nodup : (List.ofFn jingfangName).Nodup ∧
    ((List.finRange 4).flatMap fun j ↦ List.ofFn fun i ↦ yanYueName (i,j)).Nodup := by
  decide +kernel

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
