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

def tripleCount (A : Finset (ZMod n)) (s t : ZMod n) :=
  (Finset.univ.filter fun x ↦ x ∈ A ∧ x+s ∈ A ∧ x+t ∈ A).card

theorem triple_eq_count (A : Finset (ZMod n)) (s t : ZMod n) :
    triple A s t = (tripleCount A s t : ℂ) := by
  rw [triple, mixed, tripleCount, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : x ∈ A
  · by_cases g : x+s ∈ A <;> simp [pulse, h, g]
  · simp [pulse, h]

theorem triple_norm {A B : Finset (ZMod n)} (h : triple A = triple B) (k : ZMod n) :
    ‖dft (pulse A) k‖ = ‖dft (pulse B) k‖ := by
  refine (homometric_iff A B).mp ?_ k
  intro t
  have eq (S : Finset (ZMod n)) : tripleCount S t 0 = correlation S t := by
    unfold tripleCount correlation pairCount
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter, add_zero]
    tauto
  have e : triple A t 0 = triple B t 0 := by rw [h]
  rw [triple_eq_count, triple_eq_count, eq, eq] at e
  exact_mod_cast e

theorem zero_ambiguity {A B : Finset (ZMod n)} (h : triple A = triple B) (k : ZMod n) :
    dft (pulse A) k = 0 ↔ ∀ z : ℂ, dft (pulse B) k = z * dft (pulse A) k := by
  constructor
  · intro ha z
    have hb := norm_eq_zero.mp ((triple_norm h k).symm.trans (norm_eq_zero.mpr ha))
    rw [ha, hb, mul_zero]
  · intro e
    simpa using (e 1).symm.trans (e 0)

theorem phase_extension_iff (A B : Finset (ZMod n)) :
    (∃ a : ZMod n, ∀ x, x ∈ B ↔ x+a ∈ A) ↔
    ∃ q : ZMod n → ℂ, q 0 = 1 ∧ (∀ j k, q (-(j+k)) * q j * q k = 1) ∧
      ∀ k, dft (pulse B) k = q k * dft (pulse A) k := by
  constructor
  · rintro ⟨a, ha⟩
    have eq : pulse B = fun x ↦ pulse A (x + a) := by
      funext x
      simp only [pulse, ha]
    refine ⟨fun k ↦ stdAddChar (a*k), by simp, ?_, ?_⟩
    · intro j k
      rw [← map_add_eq_mul, ← map_add_eq_mul, show a * -(j+k) + a*j + a*k = 0 by ring]
      simp
    · intro k
      rw [eq, shift_dft]
  · rintro ⟨q, unit, prod, eq⟩
    obtain ⟨a, ha⟩ := phase_character q unit prod
    have e : pulse B = fun x ↦ pulse A (x + a) := by
      apply dft.injective
      funext k
      rw [eq, ha, shift_dft, mul_comm k a]
    refine ⟨a, fun x ↦ ?_⟩
    have mem (S : Finset (ZMod n)) (y : ZMod n) : y ∈ S ↔ pulse S y = 1 := by
      by_cases hs : y ∈ S <;> simp [pulse, hs]
    rw [mem B x, mem A (x + a), e]

theorem tiling_zeros {A B : Finset (ZMod n)} (h : Musiclib.Math.Rhythm.Vuza.Tiling A B)
    (k : ZMod n) (hk : k ≠ 0) (ann : ∀ x ∈ B, x*k = 0) : dft (pulse A) k = 0 := by
  obtain ⟨hc, vanish⟩ := (spectral_tiling A B).mp h
  have eq : dft (pulse B) k = dft (pulse B) 0 := by
    simp only [dft_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ B
    · rw [ann x hx, mul_zero]
    · simp [pulse, hx]
  have nz : B.card ≠ 0 := by
    intro e
    rw [e, mul_zero] at hc
    exact NeZero.ne n hc.symm
  have atZero : dft (pulse B) 0 = (B.card : ℂ) := by
    rw [dft_apply_zero]
    simp [pulse]
  exact (mul_eq_zero.mp (vanish k hk)).resolve_right (by rw [eq, atZero]; exact_mod_cast nz)

open scoped Pointwise

def firstSix : PcSet := {0, 1, 3, 4, 5, 8}
def secondSix : PcSet := {0, 3, 4, 5, 7, 8}

set_option maxHeartbeats 4000000 in
theorem same_triple :
    triple firstSix = triple secondSix ∧ I 8 • firstSix = secondSix ∧
    ¬ ∃ a : ZMod 12, ∀ x, x ∈ secondSix ↔ x+a ∈ firstSix := by
  have eq : ∀ s t, tripleCount firstSix s t = tripleCount secondSix s t := by decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  funext s t
  rw [triple_eq_count, triple_eq_count, eq]

theorem missing_phases :
    (∀ k : ZMod 12, k ≠ 0 → 6*k = 0 → dft (pulse firstSix) k = 0) ∧
    (∀ z : ℂ, dft (pulse secondSix) 2 = z * dft (pulse firstSix) 2) ∧
    ¬ ∃ q : ZMod 12 → ℂ, q 0 = 1 ∧ (∀ j k, q (-(j+k)) * q j * q k = 1) ∧
      ∀ k, dft (pulse secondSix) k = q k * dft (pulse firstSix) k := by
  have h : Musiclib.Math.Rhythm.Vuza.Tiling firstSix {0, 6} := by
    rw [tiling_iff_convolution]
    decide +kernel
  have vanish (k : ZMod 12) (hk : k ≠ 0) (he : 6*k = 0) : dft (pulse firstSix) k = 0 := by
    apply tiling_zeros h k hk
    simp [he]
  exact ⟨vanish, (zero_ambiguity same_triple.1 2).mp (vanish 2 (by decide) (by decide)),
    mt (phase_extension_iff _ _).mpr same_triple.2.2⟩

theorem third_distinguishes :
    let A : PcSet := {0, 1, 4, 6}
    let B : PcSet := {0, 1, 3, 7}
    (∀ k, ‖dft (pulse A) k‖ = ‖dft (pulse B) k‖) ∧
      triple A 1 3 = 0 ∧ triple B 1 3 = 1 := by
  dsimp only
  refine ⟨spectral_tetrachords.1, ?_⟩
  rw [triple_eq_count, triple_eq_count]
  exact ⟨by exact_mod_cast (by decide +kernel : tripleCount ({0, 1, 4, 6} : PcSet) 1 3 = 0),
    by exact_mod_cast (by decide +kernel : tripleCount ({0, 1, 3, 7} : PcSet) 1 3 = 1)⟩

end Musiclib.Math.SetTheory
