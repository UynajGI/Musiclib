import Math.Topos.Denotator
import Core.Pitch
import Mathlib.Algebra.Module.Basic

namespace Musiclib.Math.Topos.ModuleAddress
open Musiclib.Core

universe u v w

structure Change (R S : Type u) [Ring R] [Ring S]
    (M N : Type v) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] where
  scalars : R →+* S
  linear : M → N
  add : ∀ x y, linear (x + y) = linear x + linear y
  smul : ∀ (r : R) x, linear (r • x) = scalars r • linear x
  offset : N

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]
variable {M N P : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module S N] [Module T P]

def Change.atPoint (f : Change R S M N) (x : M) := f.linear x + f.offset

def identity (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    Change R R M M where
  scalars := RingHom.id R
  linear := id
  add _ _ := rfl
  smul _ _ := rfl
  offset := 0

def Change.thenMap (f : Change R S M N) (g : Change S T N P) : Change R T M P where
  scalars := g.scalars.comp f.scalars
  linear x := g.linear (f.linear x)
  add x y := by rw [f.add,g.add]
  smul r x := by simp only [f.smul,g.smul,RingHom.comp_apply]
  offset := g.atPoint f.offset

theorem composition (f : Change R S M N) (g : Change S T N P) (x : M) :
    (f.thenMap g).atPoint x = g.atPoint (f.atPoint x) := by
  simp only [Change.atPoint,Change.thenMap,g.add,add_assoc]

theorem differences (f : Change R S M N) (x y : M) :
    f.atPoint (x + y) - f.atPoint x = f.linear y := by
  rw [Change.atPoint,Change.atPoint,f.add,add_right_comm,add_sub_cancel_left]

structure Named (A : Type v) (α : Type w) where
  name : String
  value : A → α

variable {α : Type w}

def pull (f : Change R S M N) (d : Named N α) : Named M α :=
  ⟨d.name,d.value ∘ f.atPoint⟩

theorem pull_id (d : Named M α) : pull (identity R M) d = d := by
  cases d
  simp [pull,identity,Function.comp_def,Change.atPoint]

theorem pull_comp (d : Named P α) (f : Change R S M N) (g : Change S T N P) :
    pull f (pull g d) = pull (f.thenMap g) d := by
  simp only [pull,Function.comp_def,composition]

def octave : Change ℤ PitchClass12 ℤ PitchClass12 where
  scalars := Int.castRingHom PitchClass12
  linear n := n
  add x y := by simp
  smul r x := by simp [zsmul_eq_mul]
  offset := 2

def invert : Change PitchClass12 PitchClass12 PitchClass12 PitchClass12 where
  scalars := RingHom.id _
  linear x := -x
  add x y := by simp [add_comm]
  smul r x := by simp
  offset := 7

theorem octave_equivalence (n : ℤ) : octave.atPoint (n + 12) = octave.atPoint n := by
  have hz : (12 : PitchClass12) = 0 := by decide +kernel
  simp [octave,Change.atPoint,hz]

def raiseTwo : Change PitchClass12 PitchClass12 PitchClass12 PitchClass12 :=
  { identity PitchClass12 PitchClass12 with offset := 2 }

theorem order_matters : (octave.thenMap invert).atPoint 60 = 5 ∧
    (raiseTwo.thenMap invert).atPoint 0 = 5 ∧ (invert.thenMap raiseTwo).atPoint 0 = 9 ∧
    (raiseTwo.thenMap invert).atPoint 0 ≠ (invert.thenMap raiseTwo).atPoint 0 ∧
    invert.atPoint (invert.atPoint 5) = 5 := by decide +kernel

end Musiclib.Math.Topos.ModuleAddress
