import Core.Time
import Math.Performance.Groove
import Math.Performance.Tempo
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # 四维演奏事件的切丛与动态流

坐标依次为音高、起音、时值和力度。线性渐强把事件的起音时间乘以斜率后加到力度上。
力度用连续的对数单位，负值也有意义。摇摆同时映射起音和结束时刻。
-/

noncomputable section
namespace Musiclib.Performance
open scoped Manifold ContDiff
open Groove

abbrev EventSpace := ℝ × ℝ × ℝ × ℝ
abbrev PerformanceBundle := TangentBundle 𝓘(ℝ, EventSpace) EventSpace

def velocity (x : EventSpace) : EventSpace := (0,0,0,x.2.1)

def field (x : EventSpace) : TangentSpace 𝓘(ℝ, EventSpace) x := velocity x

def sectionMap (x : EventSpace) : PerformanceBundle := ⟨x,field x⟩

theorem section_base (x : EventSpace) : (sectionMap x).proj = x := rfl

theorem velocity_smooth : ContDiff ℝ ∞ velocity := by unfold velocity; fun_prop

def crescendo (t : ℝ) (x : EventSpace) : EventSpace :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2 + t*x.2.1)

theorem crescendo_smooth : ContDiff ℝ ∞ (Function.uncurry crescendo) := by
  unfold Function.uncurry crescendo
  fun_prop

def crescendoFlow : Flow ℝ EventSpace where
  toFun := crescendo
  cont' := crescendo_smooth.continuous
  map_add' t s x := by simp [crescendo, add_mul]; ring
  map_zero' x := by simp [crescendo]

/-- 每一条流线的导数都等于该点的向量场。-/
theorem integral_curve (x : EventSpace) (t : ℝ) :
    HasDerivAt (fun s ↦ crescendoFlow s x) (velocity (crescendoFlow t x)) t := by
  have d := ((hasDerivAt_id' t).mul_const x.2.1).const_add x.2.2.2
  have H := (hasDerivAt_const t x.1).prodMk ((hasDerivAt_const t x.2.1).prodMk
    ((hasDerivAt_const t x.2.2.1).prodMk d))
  simpa [crescendoFlow,crescendo,velocity] using H

def articulate (t : ℝ) (x : EventSpace) : EventSpace :=
  (x.1, x.2.1, x.2.2.1 * Real.exp t, x.2.2.2)

def articulationVelocity (x : EventSpace) : EventSpace := (0, 0, x.2.2.1, 0)

theorem articulate_smooth : ContDiff ℝ ∞ (Function.uncurry articulate) := by
  unfold Function.uncurry articulate
  fun_prop

def articulationFlow : Flow ℝ EventSpace where
  toFun := articulate
  cont' := articulate_smooth.continuous
  map_add' t s x := by simp [articulate, Real.exp_add]; ring
  map_zero' x := by simp [articulate]

theorem articulation_deriv (x : EventSpace) (t : ℝ) :
    HasDerivAt (fun s ↦ articulationFlow s x) (articulationVelocity (articulationFlow t x)) t := by
  have d := (Real.hasDerivAt_exp t).const_mul x.2.2.1
  exact (hasDerivAt_const t x.1).prodMk ((hasDerivAt_const t x.2.1).prodMk
    (d.prodMk (hasDerivAt_const t x.2.2.2)))

theorem articulation_duration (t : ℝ) (x : EventSpace) (h : 0 < x.2.2.1) :
    0 < (articulationFlow t x).2.2.1 ∧ (articulationFlow t x).2.1 = x.2.1 :=
  ⟨mul_pos h (Real.exp_pos t), rfl⟩

theorem articulation_crescendo_commute (s t : ℝ) :
    Function.Commute (articulationFlow s) (crescendoFlow t) := fun _ ↦ rfl

def timing (w : ℝ → ℝ) (x : EventSpace) : EventSpace :=
  (x.1,w x.2.1,w (x.2.1+x.2.2.1) - w x.2.1,x.2.2.2)

theorem duration_positive {w : ℝ → ℝ} (hw : StrictMono w) {x : EventSpace} (hx : 0 < x.2.2.1) :
    0 < (timing w x).2.2.1 := sub_pos.mpr (hw (lt_add_of_pos_right _ hx))

def dynamics (gain : ℝ → ℝ) (x : EventSpace) : EventSpace :=
  (x.1,x.2.1,x.2.2.1,gain x.2.2.2)

theorem independent_commute (w gain : ℝ → ℝ) :
    Function.Commute (timing w) (dynamics gain) := fun _ ↦ rfl

theorem coupled_difference (w : ℝ → ℝ) (t : ℝ) (x : EventSpace) :
    (crescendoFlow t (timing w x)).2.2.2 - (timing w (crescendoFlow t x)).2.2.2 =
      t * (w x.2.1 - x.2.1) := by
  change x.2.2.2 + t * w x.2.1 - (x.2.2.2 + t * x.2.1) = _
  ring

theorem swing_crescendo_noncommute :
    ¬ Function.Commute (timing (swing triplet)) (crescendoFlow 1) := by
  intro h
  let x : EventSpace := (60,1/2,1,0)
  have he := coupled_difference (swing triplet) 1 x
  rw [h x, sub_self] at he
  change (0:ℝ) = 1 * (swing triplet (1/2) - 1/2) at he
  rw [triplet_offbeat] at he
  norm_num at he

open Musiclib.Core

/-- 先累计谱面时值，再逐音施加演奏变换。休止只推进谱面时间。-/
def performEvents (op : EventSpace → EventSpace) (gain : ℝ) (start : Duration) :
    List Event → List EventSpace
  | [] => []
  | .rest d :: es => performEvents op gain (start + d) es
  | .note p d :: es =>
    op (p.chromatic, (start : ℚ), (d : ℚ), gain) :: performEvents op gain (start + d) es

theorem perform_append (op : EventSpace → EventSpace) (gain : ℝ) (start : Duration)
    (xs ys : List Event) :
    performEvents op gain start (xs ++ ys) = performEvents op gain start xs ++
      performEvents op gain (start + Voice.elapsed xs) ys := by
  induction xs generalizing start with
  | nil => simp [performEvents, Voice.elapsed]
  | cons e es ih => cases e <;> simp [performEvents, ih, Voice.elapsed, Event.duration, add_assoc]

def perform (op : EventSpace → EventSpace) (gain : ℝ) (score : Score) : List (List EventSpace) :=
  score.voices.map fun v ↦ performEvents op gain 0 v.events

theorem articulation_score (t : ℝ) :
    perform (articulationFlow t) 0
      ⟨[⟨[.note ⟨.C,0,4⟩ 1, .rest 1, .note ⟨.E,0,4⟩ 1]⟩]⟩ =
      [[(60,0,Real.exp t,0), (64,2,Real.exp t,0)]] := by
  change ([[((60 : ℤ), (0 : ℚ), ((1 : ℚ) : ℝ) * Real.exp t, 0),
    ((64 : ℤ), (2 : ℚ), ((1 : ℚ) : ℝ) * Real.exp t, 0)]] : List (List EventSpace)) = _
  norm_num

end Musiclib.Performance
