import Mathlib.CategoryTheory.Yoneda

/-!
# Addressed coordinates of a musical form

G. Mazzola, *Mathematical Music Theory—Status Quo 2000*, §§2.2 and 2.4,
uses module addresses, an underlying presheaf `fun(F)` for each form, and named
coordinates in `A@fun(F)`. See `Basic.lean` for the source and scope of this model.
-/

namespace Musiclib.Math.Topos

open CategoryTheory Opposite

universe u

/-- The semantic space of a form on a chosen small category of addresses `C`. -/
abbrev FormSpace (C : Type u) [SmallCategory C] := Cᵒᵖ ⥤ Type u

variable {C : Type u} [SmallCategory C]

/-- A generalized element of the form space at address `A`. -/
abbrev Coordinate (F : FormSpace C) (A : C) := F.obj (op A)

/-- At fixed address and form space, a denotator consists of a name and a coordinate. -/
structure Denotator (F : FormSpace C) (A : C) where
  name : String
  coordinate : Coordinate F A

/-- Yoneda identifies an addressed coordinate with a morphism of presheaves. -/
abbrev coordinateEquiv (F : FormSpace C) (A : C) :
    (yoneda.obj A ⟶ F) ≃ Coordinate F A := yonedaEquiv

/-- Pull a named coordinate back along an address morphism. -/
def Denotator.readdress {F : FormSpace C} {A B : C} (d : Denotator F A) (f : B ⟶ A) :
    Denotator F B := ⟨d.name, F.map f.op d.coordinate⟩

@[simp] theorem Denotator.readdress_id {F : FormSpace C} {A : C} (d : Denotator F A) :
    d.readdress (𝟙 A) = d := by
  simp [Denotator.readdress]

/-- Restricting along `f` then `g` amounts to restricting along `g ≫ f`. -/
theorem Denotator.readdress_comp {F : FormSpace C} {A B D : C} (d : Denotator F A)
    (f : B ⟶ A) (g : D ⟶ B) : (d.readdress f).readdress g = d.readdress (g ≫ f) := by
  simp [Denotator.readdress]

/-- On generalized elements seen as natural transformations, address change is precomposition. -/
theorem Denotator.readdress_yoneda {F : FormSpace C} {A B : C} (d : Denotator F A) (f : B ⟶ A) :
    (coordinateEquiv F B).symm (d.readdress f).coordinate =
      yoneda.map f ≫ (coordinateEquiv F A).symm d.coordinate :=
  (yonedaEquiv_symm_naturality_left f F d.coordinate).symm

end Musiclib.Math.Topos
