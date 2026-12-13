import Math.Tuning.Commas
import Math.Transformational.Holonomy

namespace Musiclib.Math.Tuning
open Musiclib.Transformational.KNet Finset
noncomputable section

def commaWidth : ℝ := Real.logb 2 (pythagoreanComma.val : ℝ)

theorem comma_width : commaWidth = 12 * fifth - 7 := by
  have eq : (pythagoreanComma.val : ℝ) = (3/2 : ℝ)^12 / 2^7 := by
    norm_num [pythagoreanComma]
  rw [commaWidth, eq, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, Real.logb_pow]
  norm_num [fifth, Real.logb_self_eq_one]

def Closes (δ : Fin 12 → ℝ) := ∑ i, (fifth + δ i) = 7

theorem closes_iff (δ : Fin 12 → ℝ) : Closes δ ↔ ∑ i, δ i = -commaWidth := by
  rw [Closes, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, comma_width]
  push_cast
  constructor <;> intro h <;> linarith

theorem pure_not_closed : ¬ Closes (fun _ ↦ 0) := by
  intro h
  rw [closes_iff, sum_const_zero, comma_width] at h
  linarith [pure_bounds.1]

def remainingFifth (d : ℝ) (i : Fin 12) : ℝ := if i = 0 then -commaWidth - 11*d else d

theorem eleven_equal (d : ℝ) : Closes (remainingFifth d) := by
  rw [closes_iff]
  have eq (i : Fin 12) : remainingFifth d i = d + if i = 0 then -commaWidth - 12*d else 0 := by
    unfold remainingFifth
    split <;> ring
  simp_rw [eq]
  rw [sum_add_distrib]
  simp

theorem pythagorean_meantone :
    Closes (remainingFifth 0) ∧ remainingFifth 0 0 = -commaWidth ∧
    Closes (remainingFifth (thirdCommaFifth - fifth)) ∧
    ∀ i : Fin 12, i ≠ 0 → fifth + remainingFifth (thirdCommaFifth - fifth) i = thirdCommaFifth := by
  refine ⟨eleven_equal _, by simp [remainingFifth], eleven_equal _, ?_⟩
  intro i hi
  rw [remainingFifth, ite_eq_right hi]
  ring

private theorem sum_active (s : Finset (Fin 12)) (δ : Fin 12 → ℝ) (h : ∀ i ∉ s, δ i = 0) :
    ∑ i ∈ s, δ i = ∑ i, δ i :=
  sum_subset (subset_univ s) (fun i _ hi ↦ h i hi)

theorem remaining_bound (s : Finset (Fin 12)) (δ : Fin 12 → ℝ) (hc : Closes δ)
    (pure : ∀ i ∉ s, δ i = 0) (r : ℝ) (bound : ∀ i ∈ s, |δ i| ≤ r) :
    |commaWidth| ≤ s.card * r := by
  have total := (sum_active s δ pure).trans ((closes_iff δ).mp hc)
  calc
    _ = |∑ i ∈ s, δ i| := by rw [total, abs_neg]
    _ ≤ ∑ i ∈ s, |δ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, r := sum_le_sum bound
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def spread (s : Finset (Fin 12)) (i : Fin 12) : ℝ :=
  if i ∈ s then -commaWidth / s.card else 0

theorem spread_optimal (s : Finset (Fin 12)) (hs : s.Nonempty) :
    Closes (spread s) ∧ (∀ i ∉ s, spread s i = 0) ∧
    (∀ i ∈ s, |spread s i| = |commaWidth| / s.card) ∧
    ∀ δ : Fin 12 → ℝ, Closes δ → (∀ i ∉ s, δ i = 0) →
      ∃ i ∈ s, |commaWidth| / s.card ≤ |δ i| := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have pure : ∀ i ∉ s, spread s i = 0 := fun i hi ↦ ite_eq_right hi
  have eq (i : Fin 12) (hi : i ∈ s) : spread s i = -commaWidth / s.card := ite_eq_left hi
  refine ⟨?_, pure, ?_, ?_⟩
  · rw [closes_iff, ← sum_active s _ pure, sum_congr rfl eq, sum_const, nsmul_eq_mul]
    field_simp
  · intro i hi
    rw [eq i hi, abs_div, abs_neg, abs_of_pos hp]
  · intro δ hc h
    obtain ⟨i, hi, bound⟩ := s.exists_max_image (fun j ↦ |δ j|) hs
    refine ⟨i, hi, (div_le_iff₀ hp).mpr ?_⟩
    rw [mul_comm]
    exact remaining_bound s δ hc h _ bound

theorem four_adjusted :
    let s : Finset (Fin 12) := {0, 1, 2, 3}
    Closes (spread s) ∧ spread s 2 = -commaWidth / 4 ∧ spread s 8 = 0 := by
  intro s
  have c : s.card = 4 := by decide
  exact ⟨(spread_optimal s (by decide)).1, by rw [spread, ite_eq_left (by decide), c]; norm_num,
    ite_eq_right (by decide)⟩

def neidhardtTwelfths : Fin 12 → ℕ := ![2, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 0]

def neidhardtOne (i : Fin 12) : ℝ := neidhardtTwelfths i * (-commaWidth / 12)

theorem neidhardt_amounts :
    (∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 12)), neidhardtOne i = -commaWidth / 6) ∧
    (∀ i ∈ ({4, 5, 8, 9} : Finset (Fin 12)), neidhardtOne i = -commaWidth / 12) ∧
    ∀ i ∈ ({6, 7, 10, 11} : Finset (Fin 12)), neidhardtOne i = 0 := by
  have two : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 12)), neidhardtTwelfths i = 2 := by decide
  have one : ∀ i ∈ ({4, 5, 8, 9} : Finset (Fin 12)), neidhardtTwelfths i = 1 := by decide
  have zero : ∀ i ∈ ({6, 7, 10, 11} : Finset (Fin 12)), neidhardtTwelfths i = 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> intro i hi
  · rw [neidhardtOne, two i hi, Nat.cast_ofNat]
    ring
  · rw [neidhardtOne, one i hi, Nat.cast_one, one_mul]
  · rw [neidhardtOne, zero i hi, Nat.cast_zero, zero_mul]

theorem neidhardt_closes : Closes neidhardtOne := by
  have total : ∑ i, neidhardtTwelfths i = 12 := by decide +kernel
  rw [closes_iff]
  unfold neidhardtOne
  rw [← sum_mul, ← Nat.cast_sum, total, Nat.cast_ofNat]
  ring

variable {V : Type} [Quiver V] {root : V} {L : Labels V (Multiplicative ℝ)}

theorem drift_free_iff (P : L.Routes root) :
    (∃ pitch : V → ℝ, ∀ {u v : V} (e : u ⟶ v), (L.edge e).toAdd = pitch v - pitch u) ↔
    ∀ {u v : V} (e : u ⟶ v), (P.loop e).toAdd = 0 := by
  constructor
  · rintro ⟨pitch, h⟩ u v e
    let a := fun w ↦ Multiplicative.ofAdd (pitch w)
    have sol : L.Solves a := by
      intro x y f
      change (L.edge f).toAdd + pitch x = pitch y
      rw [h f, sub_add_cancel]
    have fix := (P.solutions ⟨a, sol⟩).property e
    change P.loop e * a root = a root at fix
    change P.loop e = 1
    exact mul_right_cancel (fix.trans (one_mul _).symm)
  · intro h
    refine ⟨fun v ↦ (P.transport v).toAdd, ?_⟩
    intro u v e
    have he := h e
    change -(P.transport v).toAdd + ((L.edge e).toAdd + (P.transport u).toAdd) = 0 at he
    linarith

end
end Musiclib.Math.Tuning
