import Math.SetTheory.Fourier
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

noncomputable section
namespace Musiclib.Math.SetTheory.AbelianTiling
open AddChar

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def coefficient (A : Finset G) (χ : AddChar G ℂ) := ∑ a : A, χ a.val

theorem indicator (A : Finset G) (χ : AddChar G ℂ) :
    coefficient A χ = ∑ x : G, (if x ∈ A then (1 : ℂ) else 0) * χ x := by
  rw [coefficient, Finset.sum_coe_sort]
  simp [ite_mul]

def total (A B : Finset G) (p : A × B) := p.1.val + p.2.val

omit [Fintype G] [DecidableEq G] in
theorem product (A B : Finset G) (χ : AddChar G ℂ) :
    coefficient A χ * coefficient B χ = ∑ p : A × B, χ (total A B p) := by
  rw [coefficient, coefficient, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [total, map_add_eq_mul, Finset.mul_sum]

def multiplicity (A B : Finset G) (t : G) :=
  (Finset.univ.filter fun p : A × B ↦ total A B p = t).card

theorem inversion (A B : Finset G) (t : G) :
    ∑ χ : AddChar G ℂ, coefficient A χ * coefficient B χ * χ (-t) =
      (multiplicity A B t : ℂ) * Fintype.card G := by
  simp only [product, Finset.sum_mul, ← map_add_eq_mul]
  rw [Finset.sum_comm, multiplicity, ← Finset.sum_boole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_apply_eq_ite, ← sub_eq_add_neg]
  simp [sub_eq_zero, ite_mul]

theorem spectral_tiling (A B : Finset G) :
    (∀ t : G, ∃! p : A × B, p.1.val + p.2.val = t) ↔
      A.card * B.card = Fintype.card G ∧
      ∀ χ : AddChar G ℂ, χ ≠ 0 → coefficient A χ * coefficient B χ = 0 := by
  classical
  constructor
  · intro h
    have bij : Function.Bijective (total A B) := by
      constructor
      · intro x y e
        exact (h (total A B y)).unique e rfl
      · exact fun t ↦ (h t).exists
    let e := Equiv.ofBijective _ bij
    refine ⟨by simpa using Fintype.card_congr e, ?_⟩
    intro χ hn
    rw [product]
    exact (Fintype.sum_equiv e (fun p ↦ χ (total A B p)) χ (fun _ ↦ rfl)).trans
      (AddChar.sum_eq_zero_iff_ne_zero.mpr hn)
  · rintro ⟨hc, hz⟩ t
    have eq := inversion A B t
    rw [Finset.sum_eq_single (0 : AddChar G ℂ)] at eq
    · have at_zero (C : Finset G) : coefficient C 0 = C.card := by simp [coefficient]
      rw [at_zero, at_zero, AddChar.zero_apply, mul_one, ← Nat.cast_mul, hc] at eq
      have pos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have count : (multiplicity A B t : ℂ) = 1 :=
        mul_right_cancel₀ pos (eq.symm.trans (one_mul _).symm)
      have hm : multiplicity A B t = 1 := by exact_mod_cast count
      obtain ⟨p, hp, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hm
      refine ⟨p, (Finset.mem_filter.mp hp).2, fun q hq ↦ ?_⟩
      exact hu q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    · intro χ _ hχ
      rw [hz χ hχ, zero_mul]
    · simp

end Musiclib.Math.SetTheory.AbelianTiling
