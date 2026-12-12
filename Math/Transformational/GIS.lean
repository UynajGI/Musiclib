import Math.NeoRiemannian.Basic
import Math.Rhythm.Basic

/-! # Lewin 广义音程系统与单传递右作用 -/

noncomputable section
namespace Musiclib.Transformational
open Musiclib.Core Musiclib.Math.SetTheory Musiclib.Math.NeoRiemannian

class GIS (S G : Type*) [Group G] where
  inhabited : Nonempty S
  int : S → S → G
  int_trans : ∀ r s t, int r s * int s t = int r t
  int_unique : ∀ s i, ∃! t, int s t = i

structure SimplyTransitive (S G : Type*) [Group G] where
  inhabited : Nonempty S
  act : S → G → S
  unit : ∀ s, act s 1 = s
  assoc : ∀ s i j, act (act s i) j = act s (i * j)
  transitive : ∀ s t, ∃! i, act s i = t

variable {S G : Type*} [Group G]

def GIS.step (A : GIS S G) (s : S) (i : G) := (A.int_unique s i).choose

theorem GIS.step_iff (A : GIS S G) (s t : S) (i : G) : A.step s i = t ↔ A.int s t = i := by
  constructor
  · rintro rfl
    exact (A.int_unique s i).choose_spec.1
  · intro h
    exact (A.int_unique s i).unique (A.int_unique s i).choose_spec.1 h

def GIS.action (A : GIS S G) : SimplyTransitive S G where
  inhabited := A.inhabited
  act := A.step
  unit s := (A.step_iff _ _ _).mpr <|
    mul_left_cancel (a := A.int s s) <| by rw [A.int_trans, mul_one]
  assoc s i j := by
    symm
    rw [A.step_iff, ← A.int_trans s (A.step s i), (A.step_iff _ _ _).mp rfl,
      (A.step_iff _ _ _).mp rfl]
  transitive s t := ⟨A.int s t, (A.step_iff _ _ _).mpr rfl,
    fun i h ↦ ((A.step_iff _ _ _).mp h).symm⟩

def SimplyTransitive.interval (A : SimplyTransitive S G) (s t : S) :=
  (A.transitive s t).choose

theorem SimplyTransitive.interval_iff (A : SimplyTransitive S G) (s t : S) (i : G) :
    A.interval s t = i ↔ A.act s i = t := by
  constructor
  · rintro rfl
    exact (A.transitive s t).choose_spec.1
  · intro h
    exact (A.transitive s t).unique (A.transitive s t).choose_spec.1 h

@[instance_reducible] def SimplyTransitive.gis (A : SimplyTransitive S G) : GIS S G where
  inhabited := A.inhabited
  int := A.interval
  int_trans r s t := by
    symm
    rw [A.interval_iff, ← A.assoc, (A.interval_iff _ _ _).mp rfl,
      (A.interval_iff _ _ _).mp rfl]
  int_unique s i := ⟨A.act s i, (A.interval_iff _ _ _).mpr rfl,
    fun t h ↦ ((A.interval_iff _ _ _).mp h).symm⟩

/-- 两个方向都保留原始数据。无需选定一个原点。-/
def gisEquiv : GIS S G ≃ SimplyTransitive S G where
  toFun := GIS.action
  invFun := SimplyTransitive.gis
  left_inv A := by
    have ext (X Y : GIS S G) (h : X.int = Y.int) : X = Y := by
      cases X; cases Y; congr
    apply ext
    funext s t
    exact (A.action.interval_iff s t (A.int s t)).mpr ((A.step_iff s t _).mpr rfl)
  right_inv A := by
    have ext (X Y : SimplyTransitive S G) (h : X.act = Y.act) : X = Y := by
      cases X; cases Y; congr
    apply ext
    funext s i
    exact (A.gis.step_iff s (A.act s i) i).mpr ((A.interval_iff _ _ _).mpr rfl)

theorem gis_iff_simply_transitive : Nonempty (GIS S G) ↔ Nonempty (SimplyTransitive S G) :=
  gisEquiv.nonempty_congr

@[instance_reducible] def coordinateGIS (e : S ≃ G) : GIS S G where
  inhabited := ⟨e.symm 1⟩
  int s t := (e s)⁻¹ * e t
  int_trans r s t := by simp [mul_assoc]
  int_unique s i := by
    refine ⟨e.symm (e s * i), by simp, fun t ht ↦ e.injective ?_⟩
    rw [e.apply_symm_apply, ← ht, mul_inv_cancel_left]

instance pitchGIS : GIS PitchClass12 (Multiplicative PitchClass12) :=
  coordinateGIS Multiplicative.ofAdd

instance triadGIS : GIS Triad TI := coordinateGIS Triad.coordinates

/-- 节奏位置是 `ZMod n` 的元素。整个节奏型是位置的集合，可能有非平凡周期。-/
@[instance_reducible] def pulseGIS (n : ℕ) : GIS (ZMod n) (Multiplicative (ZMod n)) :=
  coordinateGIS Multiplicative.ofAdd

def rhythmCoordinates (n : ℕ) [NeZero n] : Finset (ZMod n) ≃ (ZMod n → ZMod 2) where
  toFun s i := if i ∈ s then 1 else 0
  invFun f := Finset.univ.filter fun i ↦ f i = 1
  left_inv s := by
    ext i
    by_cases h : i ∈ s <;> simp [h]
  right_inv f := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ x : ZMod 2, (if x = 1 then 1 else 0 : ZMod 2) = x) (f i)

instance rhythmGIS (n : ℕ) [NeZero n] :
    GIS (Finset (ZMod n)) (Multiplicative (ZMod n → ZMod 2)) :=
  coordinateGIS ((rhythmCoordinates n).trans Multiplicative.ofAdd)

theorem rhythm_interval {n : ℕ} [NeZero n] (s t : Finset (ZMod n)) (i : ZMod n) :
    ((rhythmGIS n).int s t).toAdd i = 1 ↔ (i ∈ s ∧ i ∉ t) ∨ (i ∉ s ∧ i ∈ t) := by
  change -(if i ∈ s then (1 : ZMod 2) else 0) + (if i ∈ t then 1 else 0) = 1 ↔ _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht] <;> decide

open Musiclib.Math.Rhythm.Euclidean in
theorem euclidean_interval {n : ℕ} [NeZero n] (k : ℕ) (i : ZMod n) :
    ((rhythmGIS n).int (rhythm n 0) (rhythm n k)).toAdd i = 1 ↔
      ∃ j < k, (onset n k j : ZMod n) = i := by
  rw [rhythm_interval, empty_rhythm]
  simp [rhythm]

end Musiclib.Transformational
