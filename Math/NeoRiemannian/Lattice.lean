import Math.NeoRiemannian.Realization
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The fifth/major-third lattice and its twelve-tone quotient -/

namespace Musiclib.Math.NeoRiemannian.Tonnetz

open Musiclib.Core

abbrev Lattice := ℤ × ℤ

/-- Horizontal fifths and vertical major thirds. -/
def latticePitch : Lattice →+ PitchClass12 where
  toFun z := ((7 * z.1 + 4 * z.2 : ℤ) : PitchClass12)
  map_zero' := by simp
  map_add' a b := by simp [mul_add]; ring

/-- Convert fifth/third coordinates to the coordinates of the triangulated torus. -/
def gridBasis : Lattice ≃+ Lattice where
  toFun z := (z.1 + z.2, z.1)
  invFun z := (z.2, z.1 - z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' a b := by ext <;> simp <;> abel

theorem lattice_kernel (z : Lattice) : z ∈ latticePitch.ker ↔
    (3 : ℤ) ∣ (gridBasis z).1 ∧ (4 : ℤ) ∣ (gridBasis z).2 := by
  change ((7 * z.1 + 4 * z.2 : ℤ) : ZMod 12) = 0 ↔ 3 ∣ z.1 + z.2 ∧ 4 ∣ z.1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (12 : ℤ) ∣ 7 * z.1 + 4 * z.2 ↔ _
  omega

theorem latticePitch_surjective : Function.Surjective latticePitch := by
  intro p
  refine ⟨(-(p.val : ℤ), 2 * (p.val : ℤ)), ?_⟩
  change ((7 * -(p.val : ℤ) + 4 * (2 * (p.val : ℤ)) : ℤ) : PitchClass12) = p
  rw [show 7 * -(p.val : ℤ) + 4 * (2 * (p.val : ℤ)) = p.val by omega]
  simp

noncomputable def latticeQuotient : (Lattice ⧸ latticePitch.ker) ≃+ PitchClass12 :=
  QuotientAddGroup.quotientKerEquivOfSurjective latticePitch latticePitch_surjective

def toGrid (z : Lattice) : Grid :=
  (⟨((z.1 + z.2) % 3).toNat, by omega⟩, ⟨(z.1 % 4).toNat, by omega⟩)

theorem label_toGrid (z : Lattice) : label (toGrid z) = latticePitch z := by
  change 4 * (((z.1 + z.2) % 3).toNat : ZMod 12) + 3 * ((z.1 % 4).toNat : ZMod 12) = _
  have h : (4 * ((z.1 + z.2) % 3) + 3 * (z.1 % 4) : ℤ) % 12 =
      (7 * z.1 + 4 * z.2) % 12 := by omega
  have e := (ZMod.intCast_eq_intCast_iff' _ _ 12).2 h
  have castRem (a n : ℤ) (hn : n ≠ 0) : ((a % n).toNat : ZMod 12) = ((a % n : ℤ) : ZMod 12) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
  rw [castRem _ 3 (by decide), castRem _ 4 (by decide)]
  simpa [latticePitch] using e

/-- The two oriented lattice faces at `z` have the same roots as the grid cells. -/
def latticeTriad (z : Lattice) : Half → Triad
  | .lower => .major (latticePitch z)
  | .upper => .minor (latticePitch z)

theorem lattice_cell (z : Lattice) (h : Half) : cellTriad (toGrid z) h = latticeTriad z h := by
  cases h <;> simp [cellTriad, latticeTriad, label_toGrid]

inductive Flip where | P | L | R

/-- Reflect a face across one of its three edges, before quotienting by periods. -/
def flipFace (z : Lattice) (h : Half) (f : Flip) : Lattice × Half :=
  let delta : Lattice := match f with | .P => 0 | .L => (0, 1) | .R => (-1, 1)
  match h with
  | .lower => (z + delta, .upper)
  | .upper => (z - delta, .lower)

theorem flipFace_involutive (z : Lattice) (h : Half) (f : Flip) :
    flipFace (flipFace z h f).1 (flipFace z h f).2 f = (z, h) := by
  cases h <;> cases f <;> simp [flipFace]

theorem flipFace_projects (z : Lattice) (h : Half) (f : Flip) :
    latticeTriad (flipFace z h f).1 (flipFace z h f).2 =
      (match f with | .P => Triad.P | .L => Triad.L | .R => Triad.R) (latticeTriad z h) := by
  obtain ⟨hp, hl, hr⟩ := Triad.plr_major (latticePitch z)
  obtain ⟨hp', hl', hr'⟩ := Triad.plr_minor (latticePitch z)
  cases h <;> cases f <;> simp [flipFace, latticeTriad, hp, hl, hr, hp', hl', hr',
    show latticePitch (0, 1) = 4 by decide, show latticePitch (-1, 1) = -3 by decide, sub_eq_add_neg] <;> decide

/-- The lattice face has vertices root, fifth, and the appropriate major/minor third. -/
def faceVertices (z : Lattice) (h : Half) : Finset Lattice :=
  {z, z + (1, 0), z + (match h with | .lower => (0, 1) | .upper => (1, -1))}

private theorem translates_face (z w : Lattice) (h : Half) :
    faceVertices (z + w) h = (faceVertices w h).map (Equiv.addLeft z).toEmbedding := by
  cases h <;> simp [faceVertices, add_assoc]

/-- Each contextual flip shares exactly two vertices with its source in the infinite lattice. -/
theorem flipFace_edge (z : Lattice) (h : Half) (f : Flip) :
    ((faceVertices z h) ∩ faceVertices (flipFace z h f).1 (flipFace z h f).2).card = 2 := by
  have h₀ : ∀ (j : Half) (g : Flip),
      ((faceVertices 0 j) ∩ faceVertices (flipFace 0 j g).1 (flipFace 0 j g).2).card = 2 := by
    intro j g; cases j <;> cases g <;> decide
  have move : (flipFace z h f).1 = z + (flipFace 0 h f).1 ∧
      (flipFace z h f).2 = (flipFace 0 h f).2 := by
    cases h <;> cases f <;> simp [flipFace, sub_eq_add_neg]
  rw [move.1, move.2, translates_face, show faceVertices z h = _ from
    (by simpa only [add_zero] using translates_face z 0 h), ← Finset.map_inter, Finset.card_map]
  exact h₀ h f

/-- Euler characteristic of the triangulation used in `realizationHomeomorphTorus`. -/
theorem eulerCharacteristic : (Fintype.card PitchClass12 : ℤ) - edges.card + triangles.card = 0 := by
  rw [faceCounts.1, faceCounts.2.1, faceCounts.2.2]
  decide

end Musiclib.Math.NeoRiemannian.Tonnetz
