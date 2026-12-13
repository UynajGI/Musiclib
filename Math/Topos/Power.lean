import Math.Topos.Denotator
import Mathlib.CategoryTheory.Topos.Sheaf
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

namespace Musiclib.Math.Topos
open CategoryTheory MonoidalCategory MonoidalClosed
noncomputable section

universe u

variable {C : Type u} [SmallCategory C]

abbrev internalPower (F : FormSpace C) : FormSpace C :=
  (ihom F).obj (Presheaf.classifier C).Ω

def powerPredicate (F H : FormSpace C) :
    (H ⟶ internalPower F) ≃ (H ⊗ F ⟶ (Presheaf.classifier C).Ω) where
  toFun f := (β_ H F).hom ≫ uncurry f
  invFun g := curry ((β_ H F).inv ≫ g)
  left_inv f := by simp
  right_inv g := by simp

def powerSubobject (F H : FormSpace C) : (H ⟶ internalPower F) ≃ Subobject (H ⊗ F) :=
  (powerPredicate F H).trans (Presheaf.classifier C).representableBy.homEquiv

theorem power_natural (F : FormSpace C) {H K : FormSpace C} (f : K ⟶ H)
    (g : H ⟶ internalPower F) :
    powerSubobject F K (f ≫ g) = (Subobject.pullback (f ▷ F)).obj (powerSubobject F H g) := by
  have h : powerPredicate F K (f ≫ g) = f ▷ F ≫ powerPredicate F H g := by
    change (β_ K F).hom ≫ uncurry (f ≫ g) = f ▷ F ≫ (β_ H F).hom ≫ uncurry g
    rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
  change (Presheaf.classifier C).representableBy.homEquiv (powerPredicate F K (f ≫ g)) = _
  rw [h]
  exact (Presheaf.classifier C).representableBy.homEquiv_comp (f ▷ F) (powerPredicate F H g)

def powerSections (F : FormSpace C) (A : C) :
    Coordinate (internalPower F) A ≃ Subobject (yoneda.obj A ⊗ F) :=
  (coordinateEquiv (internalPower F) A).symm.trans (powerSubobject F (yoneda.obj A))

end
end Musiclib.Math.Topos
