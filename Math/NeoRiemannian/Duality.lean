import Math.NeoRiemannian.Basic

/-! # Simply transitive duality of the T/I and P/L/R permutation groups -/

namespace Musiclib.Math.NeoRiemannian.Triad

open Musiclib.Math.SetTheory

private abbrev base : Triad := coordinates.symm 1

@[simp] private theorem left_base (g : TI) : tiPerm g base = coordinates.symm g := by
  apply coordinates.injective
  simp [base]

@[simp] private theorem right_base (g : TI) : contextualPerm g base = coordinates.symm g⁻¹ := by
  apply coordinates.injective
  simp [base]

/-- Every ordered pair of triads determines exactly one element of the permutation subgroup. -/
def SimplyTransitive (H : Subgroup (Equiv.Perm Triad)) : Prop :=
  ∀ a b : Triad, ∃! p : H, p.val a = b

private theorem range_regular (f : TI →* Equiv.Perm Triad)
    (unique : ∀ a b : Triad, ∃! g : TI, f g a = b) : SimplyTransitive f.range := by
  intro a b
  obtain ⟨g, hg, hu⟩ := unique a b
  refine ⟨⟨f g, ⟨g, rfl⟩⟩, hg, ?_⟩
  rintro ⟨p, ⟨k, rfl⟩⟩ hk
  exact Subtype.ext (congrArg f (hu k hk))

theorem ti_simplyTransitive : SimplyTransitive tiPerm.range := by
  apply range_regular
  intro a b
  refine ⟨coordinates b * (coordinates a)⁻¹, ?_, ?_⟩
  · apply coordinates.injective
    rw [coordinates_tiPerm, inv_mul_cancel_right]
  · intro g hg
    exact eq_mul_inv_iff_mul_eq.mpr (by simpa using congrArg coordinates hg)

theorem plr_simplyTransitive : SimplyTransitive PLR := by
  rw [plr_eq_range]
  apply range_regular
  intro a b
  refine ⟨(coordinates b)⁻¹ * coordinates a, ?_, ?_⟩
  · apply coordinates.injective
    rw [coordinates_contextualPerm]; simp
  · intro g hg
    have h : coordinates a * g⁻¹ = coordinates b := by simpa using congrArg coordinates hg
    rw [← h]; simp

private theorem left_right (g h : TI) : tiPerm g * contextualPerm h = contextualPerm h * tiPerm g := by
  ext c
  apply coordinates.injective
  simp [Equiv.Perm.mul_apply, mul_assoc]

/-- Both equalities are in the full symmetric group on major and minor triads. -/
theorem dualCentralizers :
    Subgroup.centralizer (tiPerm.range : Set (Equiv.Perm Triad)) = PLR ∧
    Subgroup.centralizer (PLR : Set (Equiv.Perm Triad)) = tiPerm.range := by
  rw [plr_eq_range]
  constructor
  · ext f
    constructor
    · intro hf
      let k := coordinates (f base)
      refine ⟨k⁻¹, ?_⟩
      ext c
      apply coordinates.injective
      have h := congrArg (fun p : Equiv.Perm Triad => coordinates (p base))
        (Subgroup.mem_centralizer_iff.mp hf (tiPerm (coordinates c)) ⟨_, rfl⟩)
      rw [coordinates_contextualPerm, inv_inv]
      simpa only [Equiv.Perm.mul_apply, coordinates_tiPerm, left_base, Equiv.symm_apply_apply, k] using h
    · rintro ⟨g, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨h, rfl⟩
      exact left_right h g
  · ext f
    constructor
    · intro hf
      refine ⟨coordinates (f base), ?_⟩
      ext c
      apply coordinates.injective
      have h := congrArg (fun p : Equiv.Perm Triad => coordinates (p base))
        (Subgroup.mem_centralizer_iff.mp hf (contextualPerm (coordinates c)⁻¹) ⟨_, rfl⟩)
      rw [coordinates_tiPerm]
      simpa only [Equiv.Perm.mul_apply, coordinates_contextualPerm, right_base, inv_inv,
        Equiv.symm_apply_apply] using h
    · rintro ⟨g, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨h, rfl⟩
      exact (left_right g h).symm

end Musiclib.Math.NeoRiemannian.Triad
