import Math.SetTheory.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # 等势基本空间上的 Lerdahl 距离

选定十二个大调和每调七个自然三和弦，共 84 个带调性语境的状态。
调性及根音都按五度次序编码。各层只记录音级，所以八度层恰含根音一个音级。
-/

namespace Musiclib.Cognition.TPS
open Musiclib.Core Musiclib.Math.SetTheory

structure State where
  key : ZMod 12
  degree : ZMod 7
  deriving DecidableEq

/-- 调内五度次序为 I、V、ii、vi、iii、vii°、IV。-/
def scaleStep : ZMod 7 → PitchClass12 := ![0,7,2,9,4,11,5]

def relative (x : State) (d : ZMod 7) := 7*x.key + scaleStep (x.degree + d)

def layer (x : State) : Fin 5 → PcSet :=
  ![{relative x 0}, {relative x 0,relative x 1},
    {relative x 0,relative x 1,relative x 4},
    Finset.univ.image (relative x), Finset.univ]

set_option maxHeartbeats 3000000 in
theorem layer_card (x : State) (i : Fin 5) : (layer x i).card = (![1,2,3,7,12] : Fin 5 → ℕ) i := by
  obtain ⟨k,d⟩ := x
  revert k d i
  decide +kernel

def circle {n : ℕ} [NeZero n] (x y : ZMod n) := min (x-y).val (y-x).val

def changed (x y : State) := ∑ i, (layer y i \ layer x i).card

def delta (x y : State) := circle x.key y.key + circle x.degree y.degree + changed x y

private theorem change_triangle (a b c : PcSet) :
    (c \ a).card ≤ (b \ a).card + (c \ b).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  by_cases h : p ∈ b
  · exact Or.inl ⟨h,hp.2⟩
  · exact Or.inr ⟨hp.1,h⟩

theorem tps_triangle_inequality (x y z : State) : delta x z ≤ delta x y + delta y z := by
  have H₁ : ∀ a b c : ZMod 12, circle a c ≤ circle a b + circle b c := by decide +kernel
  have H₂ : ∀ a b c : ZMod 7, circle a c ≤ circle a b + circle b c := by decide +kernel
  have H₃ : changed x z ≤ changed x y + changed y z := by
    rw [changed, changed, changed, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ change_triangle _ _ _
  have := H₁ x.key y.key z.key
  have := H₂ x.degree y.degree z.degree
  unfold delta
  omega

theorem delta_symm (x y : State) : delta x y = delta y x := by
  have h : changed x y = changed y x := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_sdiff_comm (by rw [layer_card,layer_card])
  unfold delta circle
  rw [h, min_comm (x.key-y.key).val, min_comm (x.degree-y.degree).val]

@[simp] theorem delta_self (x : State) : delta x x = 0 := by simp [delta, circle, changed]

theorem delta_zero_iff (x y : State) : delta x y = 0 ↔ x = y := by
  constructor
  · intro h
    have c {n : ℕ} [NeZero n] (u v : ZMod n) (e : circle u v = 0) : u = v := by
      unfold circle at e
      rcases min_choice (u-v).val (v-u).val with a|a <;> rw [a] at e
      · exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp e)
      · exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp e)).symm
    unfold delta at h
    have hk := c x.key y.key (by omega)
    have hd := c x.degree y.degree (by omega)
    cases x; cases y; congr
  · rintro rfl; simp

/-- 自带上述距离的度量结构，拓扑由此距离诱导。-/
noncomputable instance : MetricSpace State where
  dist x y := delta x y
  dist_self x := by simp
  dist_comm x y := by rw [delta_symm]
  dist_triangle x y z := by exact_mod_cast tps_triangle_inequality x y z
  eq_of_dist_eq_zero h := (delta_zero_iff _ _).mp (by exact_mod_cast h)

def strength (x : State) (p : PitchClass12) := (Finset.univ.filter fun i ↦ p ∈ layer x i).card

/-- 对不同音级，吸引力取目标与来源的层级权重比除以半音距离的平方。-/
def attraction (x : State) (p q : PitchClass12) : ℚ :=
  if p=q then 0 else (strength x q : ℚ) / strength x p / (circle p q : ℚ)^2

inductive Hierarchy where
  | leaf (x : State)
  | branch (head : State) (left right : Hierarchy)

def Hierarchy.root : Hierarchy → State | .leaf x | .branch x _ _ => x

def tension : Hierarchy → ℕ
  | .leaf _ => 0
  | .branch x l r => delta x l.root + delta x r.root + tension l + tension r

theorem leading_tone : attraction ⟨0,0⟩ 11 0 > attraction ⟨0,0⟩ 0 11 := by decide +kernel

end Musiclib.Cognition.TPS
