import Math.Tuning.EqualTemperament
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Prime.Basic

namespace Musiclib.Math.Tuning
noncomputable section

def Closest (x : ℝ) (z : ℤ) := ∀ w : ℤ, |x-z| ≤ |x-w|

theorem closest_iff (x : ℝ) (z : ℤ) : Closest x z ↔ |x-z| ≤ 1/2 := by
  constructor
  · exact fun h ↦ (h (round x)).trans (abs_sub_round x)
  · intro hz w
    by_contra! h
    obtain ⟨u, v⟩ := abs_lt.mp (h.trans_le hz)
    obtain ⟨l, r⟩ := abs_le.mp hz
    have lo : z < w + 1 := by exact_mod_cast (show (z:ℝ) < w + 1 by linarith)
    have hi : w < z + 1 := by exact_mod_cast (show (w:ℝ) < z + 1 by linarith)
    exact h.ne (by rw [show z = w by omega])

theorem two_closest (x : ℝ) (z w : ℤ) (lt : z < w) :
    Closest x z ∧ Closest x w ↔ w = z+1 ∧ x = z + 1/2 := by
  rw [closest_iff, closest_iff, abs_le, abs_le]
  have step : (z:ℝ) + 1 ≤ w := by exact_mod_cast (show z+1 ≤ w by omega)
  constructor
  · rintro ⟨⟨_,u⟩,⟨v,_⟩⟩
    exact ⟨by exact_mod_cast (show (w:ℝ) = z + 1 by linarith), by linarith⟩
  · rintro ⟨rfl, rfl⟩
    push_cast
    constructor <;> constructor <;> linarith

theorem nearest_round (n : ℕ) (x : ℝ) : nearest n x = round (n*x) := (round_eq _).symm

theorem period_step {b r : ℝ} (hb : 1 < b) (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    let x := Real.logb b r
    let k := nearest n x
    b ^ x = r ∧ Closest (n*x) k ∧ |x - k / (n : ℝ)| ≤ 1 / (2*n) := by
  intro x k
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have best : Closest (n*x) k := by
    unfold k
    rw [nearest_round]
    exact round_le _
  refine ⟨Real.rpow_logb (by linarith) hb.ne' hr, best, ?_⟩
  have eq : x - (k:ℝ) / n = ((n:ℝ)*x - k)/n := by field_simp
  rw [eq, abs_div, abs_of_pos pos, show 1 / (2*(n:ℝ)) = (1/2)/n by field_simp]
  exact div_le_div_of_nonneg_right ((closest_iff _ _).mp best) pos.le

variable {ι : Type*}

def weightInterval (a b : ι → ℝ) (i : ι) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ j, (b i < b j → (a i - a j) / (b j - b i) ≤ t) ∧
    (b j < b i → t ≤ (a j - a i) / (b i - b j)) ∧ (b j = b i → a i ≤ a j)}

theorem weight_interval_iff (a b : ι → ℝ) (i : ι) (t : ℝ) :
    t ∈ weightInterval a b i ↔ 0 ≤ t ∧ ∀ j, a i + t * b i ≤ a j + t * b j := by
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  constructor
  · rintro ⟨l, u, eq⟩
    rcases lt_trichotomy (b i) (b j) with h | h | h
    · linarith [(div_le_iff₀ (sub_pos.mpr h)).mp (l h)]
    · rw [h]; linarith [eq h.symm]
    · linarith [(le_div_iff₀ (sub_pos.mpr h)).mp (u h)]
  · intro h
    refine ⟨fun lt ↦ (div_le_iff₀ (sub_pos.mpr lt)).mpr (by linarith),
      fun lt ↦ (le_div_iff₀ (sub_pos.mpr lt)).mpr (by linarith), ?_⟩
    intro he
    rw [he] at h
    linarith

theorem weight_cover [Fintype ι] [Nonempty ι] (a b : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ i, t ∈ weightInterval a b i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j ↦ a j + t * b j)
    Finset.univ_nonempty
  exact ⟨i, (weight_interval_iff _ _ _ _).mpr ⟨ht, fun j ↦ hi j (Finset.mem_univ j)⟩⟩

theorem energy_interval (divisions : ι → ℕ) (i : ι) (t : ℝ) :
    t ∈ weightInterval (fun j ↦ squaredError (divisions j) fifth)
      (fun j ↦ squaredError (divisions j) majorThird) i ↔
    0 ≤ t ∧ ∀ j, energy 1 t (divisions i) ≤ energy 1 t (divisions j) := by
  rw [weight_interval_iff]
  simp only [energy, one_mul]

def Optimal (a b : ι → ℝ) (α β : ℝ) (i : ι) :=
  ∀ j, α * a i + β * b i ≤ α * a j + β * b j

theorem optimal_iff (a b : ι → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (i : ι) :
    Optimal a b α β i ↔
      if α = 0 then β = 0 ∨ ∀ j, b i ≤ b j else β / α ∈ weightInterval a b i := by
  rcases hα.eq_or_lt with e | pos
  · subst α
    rcases hβ.eq_or_lt with e | pos
    · subst β
      simp [Optimal]
    · simp [Optimal, pos.ne', mul_le_mul_iff_right₀ pos]
  · have scale (j : ι) : α * a j + β * b j = α * (a j + β / α * b j) := by
      field_simp
    rw [Optimal, ite_eq_right pos.ne', weight_interval_iff, and_iff_right (div_nonneg hβ pos.le)]
    exact forall_congr' fun j ↦ by rw [scale, scale, mul_le_mul_iff_right₀ pos]

theorem optimal_exists [Fintype ι] [Nonempty ι] (a b : ι → ℝ) (α β : ℝ) :
    ∃ i, Optimal a b α β i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j ↦ α*a j + β*b j)
    Finset.univ_nonempty
  exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩

theorem energy_optimal (divisions : ι → ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (i : ι) :
    (∀ j, energy α β (divisions i) ≤ energy α β (divisions j)) ↔
    if α = 0 then β = 0 ∨ ∀ j, squaredError (divisions i) majorThird ≤
      squaredError (divisions j) majorThird
    else β / α ∈ weightInterval (fun j ↦ squaredError (divisions j) fifth)
      (fun j ↦ squaredError (divisions j) majorThird) i :=
  optimal_iff (fun j ↦ squaredError (divisions j) fifth)
    (fun j ↦ squaredError (divisions j) majorThird) hα hβ i

theorem boundary_weights :
    let a : Bool → ℝ := fun i ↦ if i then 0 else 1
    let b : Bool → ℝ := fun i ↦ if i then 2 else 0
    (∀ i, Optimal a b 0 0 i) ∧ Optimal a b 0 1 false ∧ ¬ Optimal a b 0 1 true ∧
      Optimal a b 1 0 true ∧ ¬ Optimal a b 1 0 false := by
  intro a b
  norm_num [Optimal, Bool.forall_bool, a, b]

theorem weight_tie :
    let a : Bool → ℝ := fun i ↦ if i then 0 else 1
    let b : Bool → ℝ := fun i ↦ if i then 2 else 0
    1/2 ∈ weightInterval a b true ∧ 1/2 ∈ weightInterval a b false := by
  intro a b
  norm_num [weight_interval_iff, Bool.forall_bool, a, b]

def errors (x : ℝ) : Set ℝ :=
  {e | ∃ n : ℕ, 0 < n ∧ e = |x - (nearest n x : ℝ)/n|}

theorem errors_glb (x : ℝ) : IsGLB (errors x) 0 := by
  constructor
  · rintro e ⟨n, _, rfl⟩
    exact abs_nonneg _
  · intro y hy
    by_contra! pos
    obtain ⟨n, large⟩ := exists_nat_gt ((1/2 : ℝ) / y)
    have pn : (0:ℝ) < n := (by positivity : (0:ℝ) < 1/2/y).trans large
    have en := hy (show |x - (nearest n x : ℝ)/n| ∈ errors x from
      ⟨n, by exact_mod_cast pn, rfl⟩)
    rw [nearest_round, show x - (round (n*x):ℝ)/n = ((n:ℝ)*x-round (n*x))/n by field_simp,
      abs_div, abs_of_pos pn] at en
    nlinarith [(le_div_iff₀ pn).mp en, (div_lt_iff₀ pos).mp large, abs_sub_round (n*x)]

theorem errors_least_iff (x : ℝ) :
    (∃ e, IsLeast (errors x) e) ↔ ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, (n:ℝ)*x = z := by
  constructor
  · rintro ⟨e, he, le⟩
    have zero := le_antisymm ((errors_glb x).2 le) ((errors_glb x).1 he)
    obtain ⟨n, hn, h⟩ := he
    rw [zero, eq_comm, abs_eq_zero, sub_eq_zero] at h
    refine ⟨n, hn, nearest n x, ?_⟩
    rw [mul_comm]
    exact (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mp h
  · rintro ⟨n, hn, z, hz⟩
    have he : (nearest n x : ℝ) = z := by
      rw [nearest_round, hz, round_intCast]
    refine ⟨0, ⟨n, hn, ?_⟩, (errors_glb x).1⟩
    rw [he, ← hz, mul_div_cancel_left₀ x (by positivity : (n:ℝ) ≠ 0), sub_self, abs_zero]

theorem fifth_unattained : ¬ ∃ e, IsLeast (errors fifth) e := by
  rw [errors_least_iff]
  rintro ⟨n, hn, z, hz⟩
  have hp : 0 < fifth := by linarith [pure_bounds.1]
  have zp : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [← hz]; positivity)
  have ex : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg zp.le
  have eq : (3:ℝ)^n = 2^(z.toNat+n) := by
    apply Real.logb_injOn_pos (by norm_num : (1:ℝ) < 2) (show (0:ℝ) < 3^n by positivity)
      (show (0:ℝ) < 2^(z.toNat+n) by positivity)
    have h : Real.logb 2 3 = fifth + 1 := by
      unfold fifth
      rw [Real.logb_div (by norm_num) (by norm_num)]
      norm_num [Real.logb_self_eq_one]
    rw [Real.logb_pow, Real.logb_pow, h]
    norm_num [Real.logb_self_eq_one, ex]
    linarith
  have hnat : (3:ℕ)^n = 2^(z.toNat+n) := by exact_mod_cast eq
  have hd : 3 ∣ (2:ℕ)^(z.toNat+n) := hnat ▸ dvd_pow_self 3 hn.ne'
  exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd) (by decide)

end
end Musiclib.Math.Tuning
