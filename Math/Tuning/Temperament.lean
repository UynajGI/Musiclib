import Math.Tuning.FiveLimit
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Musiclib.Math.Tuning
noncomputable section
open scoped nonZeroDivisors

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def saturation (C : Submodule ℤ V) : Submodule ℤ V :=
  (Submodule.torsion ℤ (V ⧸ C)).comap C.mkQ

private theorem quotient_zero (C : Submodule ℤ V) (x : V) : C.mkQ x = 0 ↔ x ∈ C := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem mem_saturation (C : Submodule ℤ V) (x : V) :
    x ∈ saturation C ↔ ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ C := by
  change C.mkQ x ∈ Submodule.torsion ℤ (V ⧸ C) ↔ _
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property, ?_⟩
    rw [← quotient_zero, map_smul]
    exact hd
  · rintro ⟨d, hd, hx⟩
    refine ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩, ?_⟩
    change d • C.mkQ x = 0
    rw [← map_smul, quotient_zero]
    exact hx

theorem quotient_torsion_free_iff (C : Submodule ℤ V) :
    Submodule.torsion ℤ (V ⧸ C) = ⊥ ↔ saturation C = C := by
  constructor
  · intro h
    ext x
    change C.mkQ x ∈ Submodule.torsion ℤ (V ⧸ C) ↔ _
    rw [h, Submodule.mem_bot, quotient_zero]
  · intro h
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x, rfl⟩ := C.mkQ_surjective z
    rw [Submodule.mem_bot, quotient_zero, ← h]
    exact hz

theorem change_coordinates (C : Submodule ℤ V) (e : V ≃ₗ[ℤ] W) (x : V) :
    (e x ∈ C.map e.toLinearMap ↔ x ∈ C) ∧
    (e x ∈ saturation (C.map e.toLinearMap) ↔ x ∈ saturation C) := by
  have coord (y : V) : e y ∈ C.map e.toLinearMap ↔ y ∈ C := by
    constructor
    · rintro ⟨z, hz, eq⟩
      exact e.injective (show e z = e y from eq) ▸ hz
    · exact fun hy ↦ ⟨y, hy, rfl⟩
  refine ⟨coord x, ?_⟩
  rw [mem_saturation, mem_saturation]
  exact exists_congr fun d ↦ and_congr_right fun _ ↦ by rw [← map_smul, coord]

theorem matrix_saturation {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℤ) (x : ι → ℤ) :
    x ∈ saturation (Submodule.span ℤ (Set.range A.col)) ↔
      ∃ d : ℤ, d ≠ 0 ∧ ∃ c : κ → ℤ, A.mulVec c = d • x := by
  rw [← Matrix.range_mulVecLin, mem_saturation]
  rfl

theorem kill_columns {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix τ ι ℤ) :
    saturation (LinearMap.range A.mulVecLin) ≤ LinearMap.ker B.mulVecLin ↔ B * A = 0 := by
  constructor
  · intro h
    have all (j : κ) : A.col j ∈ LinearMap.range A.mulVecLin := by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
    ext i j
    have hc : A.col j ∈ saturation (LinearMap.range A.mulVecLin) := by
      apply (mem_saturation _ (A.col j)).mpr
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      exact all j
    exact congrFun (LinearMap.mem_ker.mp (h hc)) i
  · intro h x hx
    obtain ⟨d, hd, c, he⟩ := (mem_saturation _ _).mp hx
    have hz : d • B.mulVecLin x = 0 := by
      rw [← map_smul, ← he]
      change (B.mulVecLin.comp A.mulVecLin) c = _
      rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_zero, LinearMap.zero_apply]
    rw [LinearMap.mem_ker]
    funext i
    have hi : d * B.mulVecLin x i = 0 := by simpa [zsmul_eq_mul] using congrFun hz i
    exact (mul_eq_zero.mp hi).resolve_left hd

def syntonicVector : Exponents := (-4, 4, -1)

theorem doubled_comma :
    let u := syntonicVector
    let C := Submodule.span ℤ ({(2 : ℤ) • u} : Set Exponents)
    u ∉ C ∧ u ∈ saturation C ∧ C.mkQ u ≠ 0 ∧ (2 : ℤ) • C.mkQ u = 0 ∧
    ∀ a b c, steps a b c ((2 : ℤ) • u) = 0 ↔ steps a b c u = 0 := by
  intro u C
  have twice : (2 : ℤ) • u ∈ C := Submodule.mem_span_singleton_self _
  have miss : u ∉ C := by
    intro h
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp h
    have last := congrArg (fun z : Exponents ↦ z.2.2) hk
    norm_num [u, syntonicVector, zsmul_eq_mul] at last
    omega
  refine ⟨miss, (mem_saturation _ _).mpr ⟨2, by norm_num, twice⟩,
    mt (quotient_zero C u).mp miss, ?_, ?_⟩
  · rw [← map_smul, quotient_zero]
    exact twice
  · intro a b c
    rw [map_zsmul, zsmul_eq_mul, mul_eq_zero]
    norm_num

theorem rational_span_double {M : Type*} [AddCommGroup M] [Module ℚ M] (u : M) :
    Submodule.span ℚ ({(2 : ℚ) • u} : Set M) = Submodule.span ℚ {u} := by
  apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · exact ⟨2, rfl⟩
  · exact ⟨1/2, by rw [smul_smul]; norm_num⟩

end
end Musiclib.Math.Tuning
