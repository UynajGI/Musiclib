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

def shift (k : ZMod 12) (x : State) : State := ⟨x.key + k, x.degree⟩

theorem relative_shift (k : ZMod 12) (x : State) (d : ZMod 7) :
    relative (shift k x) d = relative x d + 7*k := by
  simp only [relative, shift, mul_add]
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem layer_shift (k : ZMod 12) (x : State) (i : Fin 5) :
    layer (shift k x) i = (layer x i).image (fun p ↦ p + 7*k) := by
  obtain ⟨a, b⟩ := x
  revert a b i k
  decide +kernel

theorem mem_shift (k : ZMod 12) (x : State) (i : Fin 5) (p : PitchClass12) :
    p + 7*k ∈ layer (shift k x) i ↔ p ∈ layer x i := by
  simp [layer_shift]

theorem delta_shift (k : ZMod 12) (x y : State) :
    delta (shift k x) (shift k y) = delta x y := by
  have e : changed (shift k x) (shift k y) = changed x y := by
    apply Finset.sum_congr rfl
    intro i _
    have eq : layer (shift k y) i \ layer (shift k x) i =
        (layer y i \ layer x i).image (fun p ↦ p + 7*k) := by
      ext p
      obtain ⟨q, rfl⟩ : ∃ q, q + 7*k = p := ⟨p - 7*k, sub_add_cancel _ _⟩
      simp [Finset.mem_sdiff, mem_shift]
    rw [eq, Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)]
  rw [delta, delta, e]
  simp [shift, circle]

theorem attraction_shift (k : ZMod 12) (x : State) (p q : PitchClass12) :
    attraction (shift k x) (p + 7*k) (q + 7*k) = attraction x p q := by
  simp [attraction, strength, mem_shift, circle]

def move (k : ZMod 12) : Hierarchy → Hierarchy
  | .leaf x => .leaf (shift k x)
  | .branch x l r => .branch (shift k x) (move k l) (move k r)

theorem tension_shift (k : ZMod 12) (t : Hierarchy) : tension (move k t) = tension t := by
  have root (u : Hierarchy) : (move k u).root = shift k u.root := by cases u <;> rfl
  induction t with
  | leaf => rfl
  | branch x l r hl hr => simp only [move, tension, root, delta_shift, hl, hr]

structure Frame where
  state : State
  levels : Fin 5 → PcSet

def axes (x y : State) := circle x.key y.key + circle x.degree y.degree

private theorem axes_triangle (x y z : State) : axes x z ≤ axes x y + axes y z := by
  have a : ∀ i j k : ZMod 12, circle i k ≤ circle i j + circle j k := by decide +kernel
  have b : ∀ i j k : ZMod 7, circle i k ≤ circle i j + circle j k := by decide +kernel
  unfold axes
  rw [add_add_add_comm (circle x.key y.key)]
  exact Nat.add_le_add (a _ _ _) (b _ _ _)

private theorem axes_zero (x y : State) : axes x y = 0 ↔ x = y := by
  have a : ∀ i j : ZMod 12, circle i j = 0 ↔ i = j := by decide +kernel
  have b : ∀ i j : ZMod 7, circle i j = 0 ↔ i = j := by decide +kernel
  cases x; cases y; simp [axes, a, b]

def gap (x y : Frame) := axes x.state y.state + ∑ i, (y.levels i \ x.levels i).card

theorem gap_triangle (x y z : Frame) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [add_add_add_comm (axes x.state y.state), ← Finset.sum_add_distrib]
  exact Nat.add_le_add (axes_triangle _ _ _)
    (Finset.sum_le_sum fun i _ ↦ change_triangle _ _ _)

theorem gap_symm (x y : Frame) (h : ∀ i, (x.levels i).card = (y.levels i).card) :
    gap x y = gap y x := by
  have e : axes x.state y.state = axes y.state x.state := by
    unfold axes circle
    congr 1 <;> exact min_comm _ _
  rw [gap, gap, e]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_sdiff_comm (h i).symm

theorem gap_zero (x y : Frame) (h : ∀ i, (x.levels i).card = (y.levels i).card) :
    gap x y = 0 ↔ x = y := by
  constructor
  · intro e
    rw [gap, Nat.add_eq_zero_iff, axes_zero] at e
    have l : x.levels = y.levels := by
      funext i
      have a := Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ (y.levels j \ x.levels j).card) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      rw [e.2, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at a
      exact (Finset.eq_of_subset_of_card_le a (h i).le).symm
    obtain ⟨s, u⟩ := x
    obtain ⟨t, v⟩ := y
    exact congrArg₂ Frame.mk e.1 l
  · rintro rfl; simp [gap, axes_zero]

def minor (harmonic : Bool) (s : State) : Frame :=
  let table : ZMod 7 → PitchClass12 := ![0,7,2,8,3,if harmonic then 11 else 10,5]
  let r := fun d ↦ 7*s.key + table (s.degree + d)
  ⟨s, ![{r 0}, {r 0,r 1}, {r 0,r 1,r 4}, Finset.univ.image r, Finset.univ]⟩

set_option maxHeartbeats 5000000 in
theorem minor_card (b : Bool) (s : State) (i : Fin 5) :
    ((minor b s).levels i).card = (![1,2,3,7,12] : Fin 5 → ℕ) i := by
  obtain ⟨k,d⟩ := s
  revert b k d i
  decide +kernel

theorem hidden_mode :
    gap (minor false ⟨0,0⟩) (minor true ⟨0,0⟩) = 1 ∧
    ∀ i : Fin 5, i ≠ 3 → (minor false ⟨0,0⟩).levels i = (minor true ⟨0,0⟩).levels i := by
  decide +kernel

structure Observation (α : Type*) where
  read : α → Frame
  equalSize : ∀ x y i, ((read x).levels i).card = ((read y).levels i).card

namespace Observation
variable {α : Type*} (o : Observation α)

def distance (x y : α) := gap (o.read x) (o.read y)

theorem zero_iff (x y : α) : o.distance x y = 0 ↔ o.read x = o.read y :=
  gap_zero _ _ (o.equalSize x y)

@[instance_reducible] noncomputable def pseudo : PseudoMetricSpace α where
  dist x y := o.distance x y
  dist_self x := by rw [(o.zero_iff x x).mpr rfl, Nat.cast_zero]
  dist_comm x y := congrArg Nat.cast (gap_symm _ _ (o.equalSize x y))
  dist_triangle x y z := by
    exact_mod_cast gap_triangle (o.read x) (o.read y) (o.read z)

theorem separates_iff : (∀ x y, o.distance x y = 0 → x = y) ↔ Function.Injective o.read := by
  constructor
  · exact fun h x y e ↦ h x y ((o.zero_iff x y).mpr e)
  · exact fun h x y e ↦ h ((o.zero_iff x y).mp e)

@[instance_reducible] noncomputable def metric (h : Function.Injective o.read) : MetricSpace α where
  toPseudoMetricSpace := o.pseudo
  eq_of_dist_eq_zero := by
    intro x y e
    apply (o.separates_iff.mpr h) x y
    change (o.distance x y : ℝ) = 0 at e
    exact_mod_cast e

end Observation

inductive Mode where
  | major | naturalMinor | harmonicMinor
  deriving DecidableEq

def mixedFrame : Mode → State → Frame
  | .major, s => ⟨s, layer s⟩
  | .naturalMinor, s => minor false s
  | .harmonicMinor, s => minor true s

theorem mixed_card (m : Mode) (s : State) (i : Fin 5) :
    ((mixedFrame m s).levels i).card = (![1,2,3,7,12] : Fin 5 → ℕ) i := by
  cases m
  · exact layer_card s i
  · exact minor_card false s i
  · exact minor_card true s i

def mixed (visible : Fin 5 → Bool) : Observation (Mode × State) where
  read x := ⟨x.2, fun i ↦ if visible i then (mixedFrame x.1 x.2).levels i else ∅⟩
  equalSize x y i := by
    change (if visible i then (mixedFrame x.1 x.2).levels i else (∅ : PcSet)).card =
      (if visible i then (mixedFrame y.1 y.2).levels i else (∅ : PcSet)).card
    split <;> simp [mixed_card]

theorem omitted_scale :
    let a : Mode × State := (.naturalMinor, ⟨0,0⟩)
    let b : Mode × State := (.harmonicMinor, ⟨0,0⟩)
    let mask := fun i : Fin 5 ↦ decide (i ≠ 3)
    a ≠ b ∧ (mixed (fun _ ↦ true)).distance a b = 1 ∧
      (mixed mask).distance a b = 0 ∧ ¬ Function.Injective (mixed mask).read := by
  intro a b mask
  have ne : a ≠ b := fun h ↦ (by decide : Mode.naturalMinor ≠ .harmonicMinor) (congrArg Prod.fst h)
  have eq : (mixed mask).read a = (mixed mask).read b := by
    refine congrArg₂ Frame.mk rfl (funext fun i ↦ ?_)
    by_cases hi : i = 3
    · simp [mask, hi]
    · simpa [mixed, mask, hi, a, b, mixedFrame] using hidden_mode.2 i hi
  exact ⟨ne, hidden_mode.1, ((mixed mask).zero_iff a b).mpr eq, fun h ↦ ne (h eq)⟩

end Musiclib.Cognition.TPS
