import Core.Pitch
import Mathlib.Data.Finset.Basic

/-! # 24 与 53 等分空间中的 Jins 拼接

步长是格点上的近似模型。先在未折叠的八度内标记两段的交叠关系，再投到循环音级。
-/

namespace Musiclib.Global.Maqam

inductive Grid where | quarter | comma
  deriving DecidableEq

def Grid.size : Grid → ℕ | .quarter => 24 | .comma => 53

instance (g : Grid) : NeZero g.size := ⟨by cases g <;> decide⟩

inductive Jins where | rast | bayati | hijaz | rastFive
  deriving DecidableEq

def steps : Grid → Jins → List ℕ
  | .quarter, .rast => [4,3,3]
  | .quarter, .bayati => [3,3,4]
  | .quarter, .hijaz => [2,6,2]
  | .quarter, .rastFive => [4,3,3,4]
  -- Alsiadi 53-EDO 升序步长。五音 Rast 在四音列上再接一个全音。
  | .comma, .rast => [9,7,6]
  | .comma, .bayati => [6,7,9]
  | .comma, .hijaz => [5,13,4]
  | .comma, .rastFive => [9,7,6,9]

abbrev PC (g : Grid) := ZMod g.size

def notes (g : Grid) (j : Jins) (base : PC g) : List (PC g) :=
  (steps g j).scanl (fun p d ↦ p + (d : PC g)) base

inductive Join where | disjunct | conjunct | overlapping
  deriving DecidableEq

structure Mode (g : Grid) where
  tonic : PC g
  lower : Jins
  upper : Jins
  offset : ℕ
  bound : 0 < offset ∧ offset + (steps g upper).sum ≤ g.size

def Mode.join {g : Grid} (m : Mode g) : Join :=
  let edge := (steps g m.lower).sum
  if edge < m.offset then .disjunct else if edge = m.offset then .conjunct else .overlapping

def Mode.scale {g : Grid} (m : Mode g) : Finset (PC g) :=
  (notes g m.lower m.tonic ++ notes g m.upper (m.tonic + m.offset)).toFinset

def rast24 : Mode .quarter := ⟨0,.rastFive,.rast,14,by decide⟩
def bayati24 : Mode .quarter := ⟨0,.bayati,.hijaz,14,by decide⟩
def overlap24 : Mode .quarter := ⟨0,.rastFive,.bayati,10,by decide⟩
def rast53 : Mode .comma := ⟨0,.rastFive,.rast,31,by decide⟩
def hijaz53 : Mode .comma := ⟨0,.hijaz,.bayati,31,by decide⟩

theorem glue_examples : rast24.join = .conjunct ∧ bayati24.join = .disjunct ∧
    overlap24.join = .overlapping ∧ rast53.join = .conjunct ∧
    rast24.scale = {0,4,7,10,14,18,21} ∧ rast53.scale = {0,9,16,22,31,40,47} := by
  decide +kernel

end Musiclib.Global.Maqam
