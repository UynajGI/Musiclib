import Math.Rhythm.Vuza
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.ZMod.Units

/-! # Prime dilation of the factors of a cyclic tiling -/

namespace Musiclib.Math.Rhythm.Vuza

open Finset

variable {n p : ℕ}

private abbrev RingOfMarks (n p : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod n)

private noncomputable def marks {ι : Type*} [Fintype ι] (f : ι → ZMod n) : RingOfMarks n p :=
  ∑ i, AddMonoidAlgebra.single (f i) 1

private theorem marks_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ZMod n) (g : κ → ZMod n) :
    marks (p := p) f * marks g = marks (fun t : ι × κ => f t.1 + g t.2) := by
  simp [marks, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_comm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem marks_equiv (e : ι ≃ κ) (f : κ → ZMod n) :
    marks (p := p) (fun i => f (e i)) = marks f :=
  e.sum_comp (fun j => AddMonoidAlgebra.single (f j) 1)

private theorem marks_frobenius [Fact p.Prime] (f : ι → ZMod n) :
    marks (p := p) f ^ p = marks (fun i => p • f i) := by
  let : CharP (RingOfMarks n p) p := charP_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) AddMonoidAlgebra.single_right_injective p
  simp [marks, sum_pow_char]

variable [NeZero n]

private theorem marks_tiling (f : ι → ZMod n) (g : κ → ZMod n)
    (h : Function.Bijective (fun t : ι × κ => f t.1 + g t.2)) :
    marks (p := p) f * marks g = marks id := by
  rw [marks_mul]
  exact marks_equiv (Equiv.ofBijective _ h) id

private theorem translate_marks (a : ZMod n) :
    AddMonoidAlgebra.single a (1 : ZMod p) * marks (n := n) id = marks id := by
  simp only [marks, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul, id_eq]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun x => AddMonoidAlgebra.single x 1)

private theorem mul_all_marks (f : ι → ZMod n) :
    marks (p := p) f * marks id = Fintype.card ι • marks (n := n) id := by
  rw [marks, Finset.sum_mul]
  simp [translate_marks]

private theorem pow_mul_all_marks (f : ι → ZMod n) (m : ℕ) :
    marks (p := p) f ^ m * marks id = Fintype.card ι ^ m • marks (n := n) id := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, mul_all_marks, mul_smul_comm, ih, smul_smul, pow_succ, Nat.mul_comm]

omit [NeZero n] in
private theorem coeff_marks (f : ι → ZMod n) (x : ZMod n) :
    (marks (p := p) f).coeff x = ∑ i, if f i = x then 1 else 0 := by
  simp [marks, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- After dilation of the first factor by a prime, every slot has the same number of
representations modulo that prime. The original factorization uses indexed factors. -/
theorem prime_dilation_count [Fact p.Prime] (f : ι → ZMod n) (g : κ → ZMod n)
    (h : Function.Bijective (fun t : ι × κ => f t.1 + g t.2)) (x : ZMod n) :
    (∑ t : ι × κ, if p • f t.1 + g t.2 = x then (1 : ZMod p) else 0) =
      (Fintype.card ι : ZMod p) ^ (p-1) := by
  have hp := (Fact.out : p.Prime).pos
  have heq : marks (p := p) (fun t : ι × κ => p • f t.1 + g t.2) =
      Fintype.card ι ^ (p-1) • marks (n := n) id := by
    rw [← marks_mul (fun a => p • f a) g, ← marks_frobenius f]
    calc
      _ = (marks f)^(p-1) * (marks (p := p) f * marks g) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
      _ = _ := by rw [marks_tiling f g h, pow_mul_all_marks]
  rw [← coeff_marks]
  have hall : (marks (p := p) (n := n) id).coeff x = 1 := by simp [coeff_marks]
  let ev : RingOfMarks n p →+ ZMod p := (Finsupp.applyAddHom x).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  change ev _ = _
  rw [heq, map_nsmul]
  change _ • (marks id).coeff x = _
  rw [hall, nsmul_eq_mul, mul_one, Nat.cast_pow]

/-- Dilation of the first factor by a prime not dividing its cardinality preserves unique tiling. -/
theorem prime_dilation [Fact p.Prime] (f : ι → ZMod n) (g : κ → ZMod n)
    (h : Function.Bijective (fun t : ι × κ => f t.1 + g t.2)) (hp : ¬ p ∣ Fintype.card ι) :
    Function.Bijective (fun t : ι × κ => p • f t.1 + g t.2) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, Fintype.card_congr (Equiv.ofBijective _ h)⟩
  intro x
  by_contra! hnone
  have hz := prime_dilation_count f g h x (p := p)
  have hempty : ∀ t : ι × κ, p • f t.1 + g t.2 ≠ x := hnone
  rw [Finset.sum_eq_zero (fun t _ => ite_eq_right (hempty t))] at hz
  exact (pow_ne_zero _ (by simpa [ZMod.natCast_eq_zero_iff] using hp : (Fintype.card ι : ZMod p) ≠ 0)) hz.symm

/-- Iterate prime dilations through the prime factorization of a positive multiplier. -/
theorem coprime_dilation (f : ι → ZMod n) (g : κ → ZMod n)
    (h : Function.Bijective (fun t : ι × κ => f t.1 + g t.2)) (m : ℕ) (hm : 0 < m)
    (hc : m.Coprime (Fintype.card ι)) : Function.Bijective (fun t : ι × κ => m • f t.1 + g t.2) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simpa using h
  | prime_mul p a hp ih =>
    have ⟨hp', ha⟩ := Nat.coprime_mul_iff_left.mp hc
    have : Fact p.Prime := ⟨hp⟩
    simpa only [Nat.cast_mul, nsmul_eq_mul, mul_assoc] using
      prime_dilation (fun i => a • f i) g (ih (Nat.pos_of_mul_pos_left hm) ha) (hp.coprime_iff_not_dvd.mp hp')

private theorem eq_unit_mul_gcd (x : ZMod n) :
    ∃ u : (ZMod n)ˣ, x = u * (x.val.gcd n : ℕ) := by
  obtain ⟨d, hd, u, hu, hx⟩ := ZMod.eq_unit_mul_divisor x
  have hc : u.val.Coprime n := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
  have hcast : x = ((u.val*d : ℕ) : ZMod n) := by simp [hx]
  have hgd : x.val.gcd n = d := by
    rw [hcast, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm n,
      Nat.Coprime.gcd_mul_left_cancel _ hc, Nat.gcd_eq_left hd]
  exact ⟨hu.unit, by simpa [hgd] using hx⟩

/-- A nonzero difference between entries and a difference between voices cannot lie in
the same unit orbit. The greatest common divisor with the order labels these orbits. -/
theorem difference_gcd_ne {A B : Finset (ZMod n)} (h : Tiling A B)
    (a a' : A) (b b' : B) (haa : a ≠ a') :
    (a.val-a'.val).val.gcd n ≠ (b.val-b'.val).val.gcd n := by
  intro hg
  obtain ⟨u, hu⟩ := eq_unit_mul_gcd (a.val-a'.val)
  obtain ⟨v, hv⟩ := eq_unit_mul_gcd (b.val-b'.val)
  let w := v * u⁻¹
  have heq : (w : ZMod n) * (a.val - a'.val) = b.val - b'.val := by
    rw [hu, hv, hg]; simp [w, ← mul_assoc]
  have hw : (w.val.val + n).Coprime n := by
    simpa using (ZMod.isUnit_iff_coprime w.val.val n).mp (by simp)
  have ha : A.card ∣ n := ⟨B.card, (card_mul h).symm⟩
  have hdil := coprime_dilation (fun t : A => t.val) (fun t : B => t.val) h (w.val.val+n)
    (by have := NeZero.pos n; omega) (by simpa using hw.of_dvd_right ha)
  rw [mul_sub] at heq
  have he := hdil.injective (a₁ := (a,b')) (a₂ := (a',b)) (by
    simpa [nsmul_eq_mul, add_comm] using sub_eq_sub_iff_add_eq_add.mp heq)
  exact haa (congrArg Prod.fst he)

end Musiclib.Math.Rhythm.Vuza
