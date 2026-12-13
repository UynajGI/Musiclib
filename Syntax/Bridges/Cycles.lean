import Math.SetTheory.Fourier
import Math.Tuning.FiveLimit

namespace Musiclib.Syntax.Bridges.Cycles
open Musiclib.Math.SetTheory Musiclib.Math.Tuning
variable {n m : ℕ} [NeZero n] [NeZero m]

def shift (A : Finset (ZMod n)) (t : ZMod n) := A.image (· + t)

theorem translate (e : ZMod n ≃+ ZMod m) (A : Finset (ZMod n)) (t : ZMod n) :
    (shift A t).image e = shift (A.image e) (e t) := by
  ext y
  simp only [Finset.mem_image, shift]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, by simp⟩
  · rintro ⟨z, ⟨a, ha, rfl⟩, hz⟩
    refine ⟨a + t, ⟨a, ha, rfl⟩, ?_⟩
    simpa using hz

theorem stabilizer (e : ZMod n ≃+ ZMod m) (A : Finset (ZMod n)) (t : ZMod n) :
    shift (A.image e) (e t) = A.image e ↔ shift A t = A := by
  rw [← translate]
  constructor
  · intro h
    simpa [Finset.image_image, Function.comp_def] using congrArg (Finset.image e.symm) h
  · exact fun h ↦ congrArg (Finset.image e) h

theorem differences (e : ZMod n ≃+ ZMod m) (A : Finset (ZMod n)) (t : ZMod n) :
    correlation (A.image e) (e t) = correlation A t := by
  suffices h : (correlation A t : ℂ) = correlation (A.image e) (e t) by
    exact (Nat.cast_injective h).symm
  unfold correlation
  rw [pairCount_sum, pairCount_sum]
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change _ = pulse _ (e x) * pulse _ (e x + e t)
  rw [← map_add]
  simp only [pulse, Finset.mem_image]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨ha, ⟨x + t, hb, by simp⟩⟩
  · rintro ⟨ha, z, hz, heq⟩
    have hz' : z = x + t := e.injective (by simpa using heq)
    exact ⟨ha, by simpa [hz'] using hz⟩

theorem spectrum (e : ZMod n ≃+ ZMod m) (A : Finset (ZMod n)) (χ : ZMod m → ℂ) :
    ‖∑ y ∈ A.image e, χ y‖ = ‖∑ x ∈ A, χ (e x)‖ := by
  rw [Finset.sum_image e.injective.injOn]

def counts {G : Type} (A : Finset G) (q : G → ZMod n) (a : ZMod n) : ℤ :=
  ∑ x ∈ A, if q x = a then 1 else 0

theorem pairs {G : Type} [AddCommGroup G] (A : Finset G) (q : G →+ ZMod n) (t : ZMod n) :
    weighted (counts A q) t = ∑ x ∈ A, ∑ y ∈ A, if q (y-x) = t then (1 : ℤ) else 0 := by
  unfold weighted counts
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [map_sub, sub_eq_iff_eq_add, add_comm]

def thirds : Finset Exponents := {(0,0,0), (-2,0,1), (-6,4,0)}
def twelve (x : Exponents) : ZMod 12 := (steps 12 19 28 x : ℤ)

theorem comma : twelve (-2,0,1) = 4 ∧ twelve (-6,4,0) = 4 ∧
    steps 53 84 123 (-2,0,1) = 17 ∧ steps 53 84 123 (-6,4,0) = 18 ∧
    weighted (counts thirds twelve) 0 = 5 ∧ correlation (thirds.image twelve) 0 = 2 := by
  decide +kernel

end Musiclib.Syntax.Bridges.Cycles
