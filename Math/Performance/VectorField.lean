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

end Musiclib.Performance
