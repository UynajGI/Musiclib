import Math.NeoRiemannian.Duality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.GroupAction.Basic

namespace Musiclib.Math.NeoRiemannian.Invariants
open Musiclib.Math.SetTheory Triad

variable (K G X : Type) [Field K] [Group G] [MulAction G X]

def permutation : G →* ((X → K) ≃ₗ[K] (X → K)) where
  toFun g := {
    toFun f := fun x ↦ f (g⁻¹ • x)
    invFun f := fun x ↦ f (g • x)
    left_inv f := by funext x; simp
    right_inv f := by funext x; simp
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    apply LinearEquiv.ext
    intro f
    funext x
    change f ((1 : G)⁻¹ • x) = f x
    simp
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    funext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

def fixed : Submodule K (X → K) where
  carrier := {f | ∀ (g : G) (x : X), f (g • x) = f x}
  zero_mem' _ _ := rfl
  add_mem' {_f _h} hf hh g x := congrArg₂ (· + ·) (hf g x) (hh g x)
  smul_mem' c _ hf g x := congrArg (c * ·) (hf g x)

theorem fixed_iff (f : X → K) : f ∈ fixed K G X ↔ ∀ g, permutation K G X g f = f := by
  constructor
  · exact fun h g ↦ funext (h g⁻¹)
  intro h g x
  have e := congrFun (h g⁻¹) x
  change f ((g⁻¹)⁻¹ • x) = f x at e
  rwa [inv_inv] at e

def descend : fixed K G X ≃ₗ[K] (MulAction.orbitRel.Quotient G X → K) where
  toFun f := Quotient.lift f.val (by
    intro a b hab
    obtain ⟨g,rfl⟩ := (MulAction.orbitRel_apply.mp hab)
    exact f.property g b)
  invFun f := ⟨fun x ↦ f (Quotient.mk _ x), fun g x ↦
    congrArg f (MulAction.orbitRel.Quotient.quotient_smul_eq (g := g) (a := x))⟩
  left_inv f := Subtype.ext rfl
  right_inv f := by funext q; induction q using Quotient.inductionOn; rfl
  map_add' _ _ := by funext q; induction q using Quotient.inductionOn; rfl
  map_smul' _ _ := by funext q; induction q using Quotient.inductionOn; rfl

theorem dimension [Finite X] : Module.finrank K (fixed K G X) =
    Nat.card (MulAction.orbitRel.Quotient G X) := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [(descend K G X).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]

structure Marked (M : Type) where
  chord : Triad
  mark : M

variable (M : Type)

instance [Finite M] : Finite (Marked M) :=
  Finite.of_injective (fun c : Marked M ↦ (c.chord,c.mark)) (by
    rintro ⟨a,m⟩ ⟨b,n⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

instance : MulAction TI (Marked M) where
  smul g c := ⟨tiPerm g c.chord,c.mark⟩
  one_smul c := by change Marked.mk (tiPerm 1 c.chord) c.mark = c; rw [map_one]; rfl
  mul_smul g h c := by
    change Marked.mk (tiPerm (g * h) c.chord) c.mark = _
    rw [map_mul]
    rfl

theorem marked_iff (a b : Marked M) : (MulAction.orbitRel TI (Marked M)).r a b ↔
    a.mark = b.mark := by
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  intro e
  obtain ⟨⟨p,g,hg⟩,hp,_⟩ := ti_simplyTransitive b.chord a.chord
  refine ⟨g,?_⟩
  change Marked.mk (tiPerm g b.chord) b.mark = a
  rw [hg,hp,← e]

def labels : MulAction.orbitRel.Quotient TI (Marked M) ≃ M where
  toFun := Quotient.lift Marked.mark (fun a b ↦ (marked_iff M a b).mp)
  invFun m := Quotient.mk _ ⟨.major 0,m⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a => exact Quotient.sound ((marked_iff M ⟨.major 0,a.mark⟩ a).mpr rfl)
  right_inv _ := rfl

theorem marked_dimension [Finite M] : Module.finrank K (fixed K TI (Marked M)) = Nat.card M :=
  (dimension K TI _).trans (Nat.card_congr (labels M))

theorem two_labels : Module.finrank K (fixed K TI (Marked Unit)) = 1 ∧
    Module.finrank K (fixed K TI (Marked Bool)) = 2 := by
  simp [marked_dimension, Nat.card_eq_fintype_card]

end Musiclib.Math.NeoRiemannian.Invariants
