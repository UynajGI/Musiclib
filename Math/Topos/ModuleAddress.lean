import Math.Topos.Denotator
import Core.Pitch
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Prod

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
  smul r x := by simp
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

theorem Change.ext {f g : Change R S M N} (hs : f.scalars = g.scalars)
    (hp : f.atPoint = g.atPoint) : f = g := by
  have hl : f.linear = g.linear := by
    funext y
    rw [← differences f 0 y, ← differences g 0 y, hp]
  have h := congrFun hp 0
  rw [Change.atPoint, Change.atPoint, hl] at h
  have ho := add_left_cancel h
  cases f
  cases g
  cases hs
  cases hl
  cases ho
  rfl

private def projection (s : ℤ × ℤ →+* ℤ) : Change (ℤ × ℤ) ℤ (ℤ × ℤ) ℤ where
  scalars := s
  linear _ := 0
  add _ _ := by simp
  smul _ _ := by simp
  offset := 0

theorem same_points_distinct_scalars :
    ∃ f g : Change (ℤ × ℤ) ℤ (ℤ × ℤ) ℤ, f.atPoint = g.atPoint ∧ f ≠ g := by
  refine ⟨projection (RingHom.fst ℤ ℤ), projection (RingHom.snd ℤ ℤ), rfl, ?_⟩
  intro h
  have e := congrArg (fun f : Change (ℤ × ℤ) ℤ (ℤ × ℤ) ℤ ↦ f.scalars (1, 0)) h
  exact one_ne_zero (α := ℤ) e

structure Address where
  scalar : Type u
  space : Type u
  [ring : Ring scalar]
  [group : AddCommGroup space]
  [action : Module scalar space]

attribute [instance] Address.ring Address.group Address.action

open CategoryTheory Opposite

instance : SmallCategory Address.{u} where
  Hom A B := ULift.{u+1} (Change A.scalar B.scalar A.space B.space)
  id A := ⟨identity A.scalar A.space⟩
  comp f g := ⟨f.down.thenMap g.down⟩
  id_comp f := by
    apply congrArg ULift.up
    apply Change.ext
    · rfl
    funext x
    rw [composition]
    simp [identity, Change.atPoint]
  comp_id f := by
    apply congrArg ULift.up
    apply Change.ext
    · rfl
    funext x
    rw [composition]
    simp [identity, Change.atPoint]
  assoc f g h := by
    apply congrArg ULift.up
    apply Change.ext
    · rfl
    funext x
    simp only [composition]

def namedSpace (β : Type (u + 1)) : FormSpace Address.{u} where
  obj A := Named A.unop.space β
  map f := ↾(pull f.unop.down)
  map_id A := by
    ext d
    exact pull_id (R := A.unop.scalar) d
  map_comp f g := by
    ext d
    exact (pull_comp d g.unop.down f.unop.down).symm

def namedEquiv (β : Type (u + 1)) (A : Address.{u}) :
    (yoneda.obj A ⟶ namedSpace β) ≃ Named A.space β := coordinateEquiv _ _

theorem named_pull_yoneda {β : Type (u + 1)} {A B : Address.{u}}
    (d : Named A.space β) (f : Change B.scalar A.scalar B.space A.space) :
    (namedEquiv β B).symm (pull f d) =
      yoneda.map (show B ⟶ A from ⟨f⟩) ≫ (namedEquiv β A).symm d :=
  (yonedaEquiv_symm_naturality_left (show B ⟶ A from ⟨f⟩) (namedSpace β) d).symm

end Musiclib.Math.Topos.ModuleAddress
