import Math.SetTheory.HexachordalCombinatoriality

/-! # 十二音序列与四种行变换

倒影轴固定在 0，逆行翻转列序号。二者分别作用于行的值域和定义域。
-/

namespace Musiclib.Transformational.Serialism
open Musiclib.Core Musiclib.Math.SetTheory

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def P : V4 := 1
def I : V4 := Multiplicative.ofAdd (1,0)
def R : V4 := Multiplicative.ofAdd (0,1)
def RI : V4 := Multiplicative.ofAdd (1,1)

def positions (g : V4) : Equiv.Perm (Fin 12) :=
  if g.toAdd.2 = 0 then Equiv.refl _ else Fin.revPerm

def pitches (g : V4) : Equiv.Perm PitchClass12 :=
  if g.toAdd.1 = 0 then Equiv.refl _ else Equiv.neg _

def transform (g : V4) (row : ToneRow) := ((positions g).trans row).trans (pitches g)

@[instance_reducible] def rowAction : MulAction V4 ToneRow where
  smul := transform
  one_smul _ := rfl
  mul_smul g h row := by
    have hp : ∀ a b : V4, ∀ i, positions (a*b) i = positions b (positions a i) := by
      decide +kernel
    have hv : ∀ a b : V4, ∀ p, pitches (a*b) p = pitches a (pitches b p) := by
      decide +kernel
    apply Equiv.ext
    intro i
    change pitches (g*h) (row (positions (g*h) i)) =
      pitches g (pitches h (row (positions h (positions g i))))
    rw [hp, hv]

theorem forms (row : ToneRow) (i : Fin 12) :
    transform P row i = row i ∧ transform I row i = -row i ∧
    transform R row i = row i.rev ∧ transform RI row i = -row i.rev := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- 每行都是一个移调，首列围绕首音倒影。-/
def matrix (row : ToneRow) (r c : Fin 12) := row c + (row 0 - row r)

theorem matrix_row (row : ToneRow) (r : Fin 12) :
    Function.Bijective (matrix row r) := (row.trans (Equiv.addRight (row 0 - row r))).bijective

theorem matrix_col (row : ToneRow) (c : Fin 12) :
    Function.Bijective (fun r ↦ matrix row r c) := by
  have e : (fun r ↦ matrix row r c) =
      (row.trans ((Equiv.neg _).trans (Equiv.addLeft (row c + row 0)))) := by
    funext r
    simp [matrix, sub_eq_add_neg]
  rw [e]
  exact Equiv.bijective _

def intervals (row : ToneRow) (i : Fin 11) := row i.succ - row i.castSucc

abbrev AllInterval (row : ToneRow) :=
  ∀ d : PitchClass12, d ≠ 0 → ∃! i : Fin 11, intervals row i = d

def exampleRow : ToneRow where
  toFun := ![0,1,11,2,10,3,9,4,8,5,7,6]
  invFun := ![0,1,3,5,7,9,11,10,8,6,4,2]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem all_interval_row : AllInterval exampleRow := by
  unfold AllInterval ExistsUnique
  decide +kernel

theorem all_interval_exists : ∃ row, AllInterval row := ⟨exampleRow, all_interval_row⟩

end Musiclib.Transformational.Serialism
