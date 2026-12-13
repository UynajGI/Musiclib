import Math.Rhythm.Rank
import Math.SetTheory.Orbits
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex

namespace Musiclib.Math.Rhythm.Vuza.Orbit
open Musiclib.Math.SetTheory Finset

abbrev Factors (n : ℕ) := Finset (ZMod n) × Finset (ZMod n)

variable {n : ℕ}

def Related (P Q : Factors n) : Prop :=
  ∃ (u : (ZMod n)ˣ) (a b : ZMod n),
    Q = (affineImage u a P.1, affineImage u b P.2) ∨
    Q = (affineImage u b P.2, affineImage u a P.1)

theorem related_equivalence : Equivalence (Related (n := n)) := by
  constructor
  · intro P
    exact ⟨1, 0, 0, Or.inl (by simp [affineImage])⟩
  · rintro P _ ⟨u, a, b, rfl | rfl⟩
    · exact ⟨u⁻¹, -(↑(u⁻¹) * a), -(↑(u⁻¹) * b), Or.inl (by simp only [affine_undo])⟩
    · exact ⟨u⁻¹, -(↑(u⁻¹) * b), -(↑(u⁻¹) * a), Or.inr (by simp only [affine_undo])⟩
  · rintro P _ _ ⟨u, a, b, rfl | rfl⟩ ⟨v, c, d, rfl | rfl⟩
    · exact ⟨v*u, ↑v*a+c, ↑v*b+d, Or.inl (by simp only [affine_comp])⟩
    · exact ⟨v*u, ↑v*a+c, ↑v*b+d, Or.inr (by simp only [affine_comp])⟩
    · exact ⟨v*u, ↑v*a+d, ↑v*b+c, Or.inr (by simp only [affine_comp])⟩
    · exact ⟨v*u, ↑v*a+d, ↑v*b+c, Or.inl (by simp only [affine_comp])⟩

theorem mem_affine (u : (ZMod n)ˣ) (a x : ZMod n) (A : Finset (ZMod n)) :
    (u : ZMod n) * x + a ∈ affineImage u a A ↔ x ∈ A := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := mem_image.mp h
    exact (u.mulLeft.injective (add_right_cancel e) : y = x) ▸ hy
  · intro hx
    exact mem_image.mpr ⟨x, hx, rfl⟩

theorem affine_period (u : (ZMod n)ˣ) (a t : ZMod n) (A : Finset (ZMod n)) :
    (u : ZMod n) * t ∈ periods (affineImage u a A) ↔ t ∈ periods A := by
  have step (x : ZMod n) : (u : ZMod n)*x + a + u*t = u*(x+t) + a := by ring
  constructor
  · intro h x
    have ht := h ((u : ZMod n)*x + a)
    rw [step, mem_affine, mem_affine] at ht
    exact ht
  · intro h x
    obtain ⟨y, rfl⟩ := (u.mulLeft.trans (Equiv.addRight a)).surjective x
    change (u : ZMod n)*y + a + u*t ∈ affineImage u a A ↔ u*y + a ∈ affineImage u a A
    rw [step, mem_affine, mem_affine]
    exact h y

theorem affine_aperiodic (u : (ZMod n)ˣ) (a : ZMod n) (A : Finset (ZMod n)) :
    Aperiodic (affineImage u a A) ↔ Aperiodic A := by
  constructor
  · intro h t ht
    apply u.mulLeft.injective
    change (u : ZMod n)*t = (u : ZMod n)*0
    rw [mul_zero]
    exact h _ ((affine_period u a t A).mpr ht)
  · intro h t ht
    obtain ⟨x, rfl⟩ := u.mulLeft.surjective t
    change (u : ZMod n)*x = 0
    rw [h x ((affine_period u a x A).mp ht), mul_zero]

variable [NeZero n]

theorem affine_convolution (u : (ZMod n)ˣ) (a b t : ZMod n) (A B : Finset (ZMod n)) :
    convolution A B t = convolution (affineImage u a A) (affineImage u b B) (u*t + a + b) := by
  refine card_equiv (u.mulLeft.trans (Equiv.addRight a)) fun x ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  change x ∈ A ∧ t - x ∈ B ↔ (u : ZMod n)*x + a ∈ affineImage u a A ∧
    u*t + a + b - (u*x + a) ∈ affineImage u b B
  rw [show (u : ZMod n)*t + a + b - (u*x + a) = u*(t-x) + b by ring,
    mem_affine, mem_affine]

theorem affine_tiling (u : (ZMod n)ˣ) (a b : ZMod n) (A B : Finset (ZMod n)) :
    Tiling (affineImage u a A) (affineImage u b B) ↔ Tiling A B := by
  rw [tiling_iff_convolution, tiling_iff_convolution]
  constructor
  · intro h t
    rw [affine_convolution u a b, h]
  · intro h t
    obtain ⟨x, rfl⟩ := ((u.mulLeft.trans (Equiv.addRight a)).trans (Equiv.addRight b)).surjective t
    exact (affine_convolution u a b x A B).symm.trans (h x)

theorem invariants {P Q : Factors n} (h : Related P Q) :
    (Tiling Q.1 Q.2 ↔ Tiling P.1 P.2) ∧
    ((Aperiodic Q.1 ∧ Aperiodic Q.2) ↔ Aperiodic P.1 ∧ Aperiodic P.2) ∧
    (IsVuza Q.1 Q.2 ↔ IsVuza P.1 P.2) := by
  have comm (A B : Finset (ZMod n)) : Tiling B A ↔ Tiling A B := ⟨tiling_comm, tiling_comm⟩
  obtain ⟨u, a, b, rfl | rfl⟩ := h
  · simp only [IsVuza, affine_tiling, affine_aperiodic, affine_card, iff_self, and_self]
  · simp only [IsVuza, affine_tiling, affine_aperiodic, affine_card, comm P.1 P.2]
    tauto

def encoding (A : Finset (ZMod n)) : List ℕ := (A.image ZMod.val).sort (· ≤ ·)

theorem encoding_injective : Function.Injective (encoding (n := n)) := by
  intro A B e
  have mem (S : Finset (ZMod n)) (x : ZMod n) : x.val ∈ encoding S ↔ x ∈ S := by
    simp [encoding, (ZMod.val_injective n).eq_iff]
  ext x
  rw [← mem, ← mem B, e]

def code (P : Factors n) : List ℕ ×ₗ List ℕ := toLex (encoding P.1, encoding P.2)

theorem code_injective : Function.Injective (code (n := n)) := by
  intro P Q e
  have pair : (encoding P.1, encoding P.2) = (encoding Q.1, encoding Q.2) := congrArg ofLex e
  exact Prod.ext (encoding_injective (congrArg Prod.fst pair))
    (encoding_injective (congrArg Prod.snd pair))

def Least (P Q : Factors n) := Related P Q ∧ ∀ R, Related P R → code Q ≤ code R

theorem unique_least (P : Factors n) : ∃! Q, Least P Q := by
  classical
  let S := univ.filter (Related P)
  have mem (R : Factors n) : R ∈ S ↔ Related P R := by simp [S]
  obtain ⟨Q, hq, le⟩ := S.exists_min_image code ⟨P, (mem P).mpr (related_equivalence.refl P)⟩
  have h := (mem Q).mp hq
  refine ⟨Q, ⟨h, fun R e ↦ le R ((mem R).mpr e)⟩, ?_⟩
  intro R hr
  exact code_injective (le_antisymm (hr.2 Q h) (le R ((mem R).mpr hr.1)))

noncomputable def canonical (P : Factors n) : Factors n := (unique_least P).exists.choose

theorem canonical_least (P : Factors n) : Least P (canonical P) :=
  (unique_least P).exists.choose_spec

theorem canonical_iff (P Q : Factors n) : canonical P = canonical Q ↔ Related P Q := by
  have hp := canonical_least P
  have hq := canonical_least Q
  constructor
  · intro e
    exact related_equivalence.trans (e ▸ hp.1 : Related P (canonical Q))
      (related_equivalence.symm hq.1)
  · intro h
    exact code_injective (le_antisymm (hp.2 _ (related_equivalence.trans h hq.1))
      (hq.2 _ (related_equivalence.trans (related_equivalence.symm h) hp.1)))

theorem affine_correlation (u : (ZMod n)ˣ) (a t : ZMod n) (A : Finset (ZMod n)) :
    correlation A t = correlation (affineImage u a A) (u*t) := by
  refine card_equiv (u.mulLeft.trans (Equiv.addRight a)) fun x ↦ ?_
  simp only [mem_filter, mem_univ, true_and]
  change x ∈ A ∧ x + t ∈ A ↔ (u : ZMod n)*x + a ∈ affineImage u a A ∧
    u*x + a + u*t ∈ affineImage u a A
  rw [show (u : ZMod n)*x + a + u*t = u*(x+t) + a by ring, mem_affine, mem_affine]

theorem different_orbits :
    let A : Finset (ZMod 16) := {0, 1, 2, 3}
    let B : Finset (ZMod 16) := {0, 4, 8, 12}
    let C : Finset (ZMod 16) := {0, 1, 2, 7}
    Tiling A B ∧ Tiling C B ∧ A.card = C.card ∧ C.card = B.card ∧ ¬ Related (A, B) (C, B) := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · rw [tiling_iff_convolution]; decide +kernel
  · rw [tiling_iff_convolution]; decide +kernel
  have ac : correlation ({0, 1, 2, 3} : Finset (ZMod 16)) 1 = 3 := by decide +kernel
  have nc : ∀ t : ZMod 16, correlation {0, 1, 2, 7} t ≠ 3 := by decide +kernel
  have nb : ∀ t : ZMod 16, correlation {0, 4, 8, 12} t ≠ 3 := by decide +kernel
  rintro ⟨u, a, b, e | e⟩
  · have eq := congrArg Prod.fst e
    dsimp only at eq
    rw [affine_correlation u a, ← eq] at ac
    exact nc _ ac
  · have eq := congrArg Prod.snd e
    dsimp only at eq
    rw [affine_correlation u a, ← eq] at ac
    exact nb _ ac

end Musiclib.Math.Rhythm.Vuza.Orbit
