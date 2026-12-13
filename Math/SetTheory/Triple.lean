import Math.SetTheory.Fourier

noncomputable section
namespace Musiclib.Math.SetTheory
open ZMod AddChar

variable {n : ℕ} [NeZero n]

def mixed (f g : ZMod n → ℂ) (t : ZMod n) := ∑ x, f x * g (x + t)

def triple (A : Finset (ZMod n)) (s t : ZMod n) :=
  mixed (fun x ↦ pulse A x * pulse A (x + s)) (pulse A) t

theorem dft_mixed (f g : ZMod n → ℂ) (k : ZMod n) :
    dft (mixed f g) k = dft f (-k) * dft g k := by
  simp only [dft_apply, mixed, smul_eq_mul, mul_neg, neg_neg]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t ↦ ?_
  change _ = stdAddChar (x * k) * f x * (stdAddChar (-((x + t) * k)) * g (x + t))
  rw [show -(t * k) = x * k + -((x + t) * k) by ring, map_add_eq_mul]
  ring

theorem bispectrum (A : Finset (ZMod n)) (j k : ZMod n) :
    dft (fun s ↦ dft (triple A s) k) j =
      dft (pulse A) (-(j + k)) * dft (pulse A) j * dft (pulse A) k := by
  let f := fun x : ZMod n ↦ stdAddChar (x * k) * pulse A x
  have eq : (fun s ↦ dft (triple A s) k) = fun s ↦ mixed f (pulse A) s * dft (pulse A) k := by
    funext s
    have e : triple A s = mixed (fun x ↦ pulse A x * pulse A (x + s)) (pulse A) := rfl
    rw [e, dft_mixed]
    simp only [dft_apply, mixed, f, smul_eq_mul, mul_neg, neg_neg, mul_assoc]
  rw [eq, dft_mul_const]
  change dft (mixed f (pulse A)) j * _ = _
  rw [dft_mixed]
  have e : dft f (-j) = dft (pulse A) (-(j + k)) := by
    simp only [dft_apply, f, smul_eq_mul, mul_neg, neg_neg, mul_add, map_add_eq_mul, mul_assoc]
  rw [e]

private theorem shift_dft (f : ZMod n → ℂ) (a k : ZMod n) :
    dft (fun x ↦ f (x + a)) k = stdAddChar (a * k) * dft f k := by
  simp only [dft_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x ↦ ?_
  change _ = stdAddChar (a * k) * (stdAddChar (-((x + a) * k)) * f (x + a))
  rw [show -(x * k) = a * k + -((x + a) * k) by ring, map_add_eq_mul, mul_assoc]

private theorem phase_character (q : ZMod n → ℂ) (unit : q 0 = 1)
    (prod : ∀ j k, q (-(j + k)) * q j * q k = 1) :
    ∃ a : ZMod n, ∀ k, q k = stdAddChar (k * a) := by
  have map (j k : ZMod n) : q (j + k) = q j * q k := by
    have e := prod (j + k) 0
    rw [unit, mul_one, add_zero] at e
    have nz : q (-(j + k)) ≠ 0 := left_ne_zero_of_mul_eq_one e
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, prod, e]
  have nz : ∃ a, dft q a ≠ 0 := by
    by_contra! h
    have eq : q = 0 := dft.injective ((funext h).trans (map_zero dft).symm)
    exact one_ne_zero (α := ℂ) (unit.symm.trans (congrFun eq 0))
  obtain ⟨a, ha⟩ := nz
  refine ⟨a, fun k ↦ mul_right_cancel₀ ha ?_⟩
  have e := shift_dft q k a
  rw [show (fun x ↦ q (x + k)) = fun x ↦ q x * q k from funext (fun x ↦ map x k),
    dft_mul_const] at e
  exact (mul_comm _ _).trans e

private theorem triple_zero (A : Finset (ZMod n)) : triple A 0 0 = dft (pulse A) 0 := by
  rw [triple, mixed, dft_apply_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ A <;> simp [pulse, h]

theorem triple_iff_translate (A B : Finset (ZMod n)) (nz : ∀ k, dft (pulse A) k ≠ 0) :
    triple A = triple B ↔ ∃ a : ZMod n, ∀ x, x ∈ B ↔ x + a ∈ A := by
  constructor
  · intro h
    let q := fun k ↦ dft (pulse B) k / dft (pulse A) k
    have unit : q 0 = 1 := by
      unfold q
      rw [← triple_zero B, ← h, triple_zero, div_self (nz _)]
    have prod (j k : ZMod n) : q (-(j + k)) * q j * q k = 1 := by
      unfold q
      rw [div_mul_div_comm, div_mul_div_comm, ← bispectrum B, ← h, bispectrum,
        div_self (mul_ne_zero (mul_ne_zero (nz _) (nz _)) (nz _))]
    obtain ⟨a, ha⟩ := phase_character q unit prod
    have eq : pulse B = fun x ↦ pulse A (x + a) := by
      apply dft.injective
      funext k
      rw [shift_dft, mul_comm a k]
      exact (div_eq_iff (nz k)).mp (ha k)
    refine ⟨a, fun x ↦ ?_⟩
    have mem (S : Finset (ZMod n)) (y : ZMod n) : y ∈ S ↔ pulse S y = 1 := by
      by_cases hs : y ∈ S <;> simp [pulse, hs]
    rw [mem B x, mem A (x + a), eq]
  · rintro ⟨a, ha⟩
    funext s t
    symm
    unfold triple mixed
    refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x ↦ ?_
    change _ = pulse A (x + a) * pulse A (x + a + s) * pulse A (x + a + t)
    simp only [pulse, ha, add_right_comm x s a, add_right_comm x t a]

end Musiclib.Math.SetTheory
