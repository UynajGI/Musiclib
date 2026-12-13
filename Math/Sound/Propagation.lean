import Math.Sound.Scene
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Musiclib.Sound

theorem geometric_error {f : ℕ → ℝ} {r C : ℝ} (hr : 0 ≤ r) (hlt : r < 1)
    (hf : ∀ i, ‖f i‖ ≤ C * r ^ i) : Summable f ∧
      ∀ n, ‖(∑ i ∈ Finset.range n, f i) - ∑' i, f i‖ ≤ C * r ^ n / (1 - r) := by
  have hs := Summable.of_norm_bounded ((summable_geometric_of_lt_one hr hlt).mul_left C) hf
  exact ⟨hs, norm_sub_le_of_geometric_bound_of_hasSum hlt hf hs.hasSum⟩

namespace Scene

structure Ray where
  path : Path
  direction : Radiation

def Ray.gain (p : Ray) : ℝ :=
  p.direction.pressureRatio * (p.path.reflection / p.path.distance)

def Ray.arrival (p : Ray) (k : ℕ) (x : Signal) (t : ℕ) : ℝ :=
  if p.path.distance * k ≤ t then p.gain * x (t - p.path.distance * k) else 0

def impulseResponse (k : ℕ) (ps : List Ray) : Signal :=
  (ps.map fun p ↦ tap (p.path.distance * k) p.gain).sum

theorem arrivals (k : ℕ) (ps : List Ray) (x : Signal) (t : ℕ) :
    convolve (impulseResponse k ps) x t = (ps.map fun p ↦ p.arrival k x t).sum := by
  induction ps with
  | nil => simp [impulseResponse, convolve]
  | cons p ps ih =>
    simp only [impulseResponse, List.map_cons, List.sum_cons, convolve_add,
      Pi.add_apply, convolve_tap, Ray.arrival] at ih ⊢
    rw [ih]

theorem same_direction (k : ℕ) (d : Radiation) (ps : List Path) :
    impulseResponse k (ps.map fun p ↦ ⟨p, d⟩) = directedRoom k d ps := by
  funext t
  induction ps with
  | nil => simp [impulseResponse, directedRoom, room]
  | cons p ps ih =>
    simp only [List.map_cons, impulseResponse, List.sum_cons, Pi.add_apply,
      directedRoom, room] at ih ⊢
    rw [ih, mul_add]
    simp [Ray.gain, response, tap, mul_ite]

theorem reflection_tail (ps : ℕ → Ray) (k : ℕ) (x : Signal) (t : ℕ) {M A r : ℝ}
    (hx : ∀ j, |x j| ≤ M) (hr : 0 ≤ r) (hlt : r < 1)
    (hg : ∀ i, |(ps i).gain| ≤ A * r ^ i) :
    let f := fun i ↦ (ps i).arrival k x t
    Summable f ∧ ∀ n, ‖(∑ i ∈ Finset.range n, f i) - ∑' i, f i‖ ≤
      A * M * r ^ n / (1 - r) := by
  have ha : 0 ≤ A := by simpa using (abs_nonneg _).trans (hg 0)
  have hm := (abs_nonneg _).trans (hx 0)
  apply geometric_error hr hlt
  intro i
  rw [Real.norm_eq_abs, Ray.arrival]
  split
  · rw [abs_mul, mul_right_comm A M]
    exact mul_le_mul (hg i) (hx _) (abs_nonneg _) (by positivity)
  · rw [abs_zero]
    positivity

theorem cancellation :
    let p : Ray := ⟨⟨2, by decide, 1, by norm_num⟩, ⟨1, by norm_num⟩⟩
    let q : Ray := ⟨⟨2, by decide, -1 / 2, by norm_num⟩, ⟨2, by norm_num⟩⟩
    impulseResponse 1 [p, q] = 0 ∧ room 1 [p.path, q.path] 2 = 1 / 4 := by
  constructor
  · funext t
    by_cases h : t = 2 <;> norm_num [impulseResponse, Ray.gain, tap, h]
  · norm_num [room, response, tap]

end Scene

namespace DiffuseRoom

def energyAt (r : DiffuseRoom) (a t : ℝ) : ℝ :=
  Real.exp (-(r.speed * r.area / (4 * r.volume) * a) * t)

theorem energyAt_eq (r : DiffuseRoom) (a : Absorption) :
    r.energyAt a.val = r.energyRatio a := rfl

theorem energy_decreases (r : DiffuseRoom) (a : Absorption) :
    StrictAnti (r.energyRatio a) := by
  intro t u h
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos (r.loss_pos a)))

theorem reaches (r : DiffuseRoom) (a : Absorption) (t : ℝ) :
    r.energyRatio a t ≤ 1 / 1000000 ↔ r.sabine a ≤ t := by
  rw [← r.sabine_decay a]
  exact (r.energy_decreases a).le_iff_le

theorem unique_time (r : DiffuseRoom) (a : Absorption) (t : ℝ) :
    r.energyRatio a t = 1 / 1000000 ↔ t = r.sabine a := by
  rw [← r.sabine_decay a]
  exact (r.energy_decreases a).injective.eq_iff

theorem shorter_iff (r : DiffuseRoom) (a b : Absorption) :
    r.sabine b < r.sabine a ↔ a < b := by
  have h : StrictAnti r.sabine := fun _ _ hab ↦ r.sabine_shorter hab
  exact h.lt_iff_lt

theorem zero_absorption (r : DiffuseRoom) (t : ℝ) :
    r.energyAt 0 t = 1 ∧ ¬ r.energyAt 0 t ≤ 1 / 1000000 := by
  norm_num [energyAt]

theorem finite_decay_iff (r : DiffuseRoom) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∃ t : ℝ, 0 < t ∧ r.energyAt a t ≤ 1 / 1000000) ↔ 0 < a := by
  constructor
  · rintro ⟨t, _, ht⟩
    exact ha.1.lt_of_ne fun e ↦ (r.zero_absorption t).2 (e.symm ▸ ht)
  · intro h
    let b : Absorption := ⟨a, h, ha.2⟩
    exact ⟨r.sabine b, r.sabine_pos b, (r.sabine_decay b).le⟩

end DiffuseRoom
end Musiclib.Sound
