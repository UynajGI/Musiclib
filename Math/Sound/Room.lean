import Core.Frequency
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

noncomputable section
open Musiclib.Core
namespace Musiclib.Sound

abbrev Signal := ℕ → ℝ

def tap (delay : ℕ) (gain : ℝ) : Signal := fun n ↦ if n = delay then gain else 0

def impulse : Signal := tap 0 1

def convolve (h x : Signal) (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), h k * x (n - k)

theorem convolve_causal (h x y : Signal) (n : ℕ) (he : ∀ k ≤ n, x k = y k) :
    convolve h x n = convolve h y n := by
  apply Finset.sum_congr rfl
  intro k _
  rw [he _ (Nat.sub_le n k)]

theorem convolve_add (h g x : Signal) : convolve (h + g) x = convolve h x + convolve g x := by
  funext n
  simp only [convolve, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem convolve_superposition (h x y : Signal) (a : ℝ) :
    convolve h (fun n ↦ a * x n + y n) = fun n ↦ a * convolve h x n + convolve h y n := by
  funext n
  simp only [convolve, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem convolve_tap (d : ℕ) (g : ℝ) (x : Signal) (n : ℕ) :
    convolve (tap d g) x n = if d ≤ n then g * x (n - d) else 0 := by
  unfold convolve
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
    · simp [tap]
    · intro k _ hk
      simp [tap, hk]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro k hk
    have h := Finset.mem_range.mp hk
    simp [tap, show k ≠ d by omega]

@[simp] theorem impulse_convolve (x : Signal) : convolve impulse x = x := by
  funext n
  simp [impulse, convolve_tap]

@[simp] theorem convolve_impulse (h : Signal) : convolve h impulse = h := by
  funext n
  unfold convolve
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · simp [impulse, tap]
  · intro k hk hne
    have hkn := Finset.mem_range.mp hk
    simp [impulse, tap, show n - k ≠ 0 by omega]

def echo (d : ℕ) (g : ℝ) : Signal := impulse + tap d g

theorem echo_response (d : ℕ) (g : ℝ) (x : Signal) (n : ℕ) :
    convolve (echo d g) x n = x n + if d ≤ n then g * x (n - d) else 0 := by
  rw [echo, convolve_add, impulse_convolve, Pi.add_apply, convolve_tap]

/-- 前 `N` 个采样中从第 `n` 点开始的剩余能量。 -/
def tailEnergy (h : Signal) (N n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, if n ≤ k then h k ^ 2 else 0

theorem tailEnergy_nonneg (h : Signal) (N n : ℕ) : 0 ≤ tailEnergy h N n := by
  apply Finset.sum_nonneg
  intro k _
  split <;> positivity

theorem tailEnergy_antitone (h : Signal) (N : ℕ) : Antitone (tailEnergy h N) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  by_cases hj : j ≤ k
  · rw [ite_eq_left hj, ite_eq_left (hij.trans hj)]
  · rw [ite_eq_right hj]
    split <;> positivity

@[simp] theorem tailEnergy_end (h : Signal) (N : ℕ) : tailEnergy h N N = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  exact ite_eq_right (Finset.mem_range.mp hk).not_ge

structure Measurement where
  response : Signal
  samples : ℕ
  excited : 0 < tailEnergy response samples 0

namespace Measurement

def decay (m : Measurement) (n : ℕ) : ℝ :=
  tailEnergy m.response m.samples n / tailEnergy m.response m.samples 0

@[simp] theorem decay_start (m : Measurement) : m.decay 0 = 1 := div_self m.excited.ne'

@[simp] theorem decay_end (m : Measurement) : m.decay m.samples = 0 := by simp [decay]

theorem decay_antitone (m : Measurement) : Antitone m.decay := fun _ _ h ↦
  div_le_div_of_nonneg_right (tailEnergy_antitone m.response m.samples h) m.excited.le

theorem decay_bounds (m : Measurement) (n : ℕ) : m.decay n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (tailEnergy_nonneg _ _ _) m.excited.le,
    (m.decay_antitone (Nat.zero_le n)).trans_eq m.decay_start⟩

private theorem crossing_exists (m : Measurement) : ∃ n, m.decay n ≤ 1 / 1000000 :=
  ⟨m.samples, by rw [decay_end]; norm_num⟩

def first60 (m : Measurement) : ℕ := Nat.find m.crossing_exists

theorem first60_bounds (m : Measurement) : 0 < m.first60 ∧ m.first60 ≤ m.samples := by
  constructor
  · have h : m.decay m.first60 ≤ 1 / 1000000 := Nat.find_spec m.crossing_exists
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, decay_start] at h
    norm_num at h
  · exact Nat.find_min' m.crossing_exists (by rw [decay_end]; norm_num)

theorem reached_iff (m : Measurement) (n : ℕ) :
    m.decay n ≤ 1 / 1000000 ↔ m.first60 ≤ n := by
  constructor
  · exact Nat.find_min' m.crossing_exists
  · intro hn
    exact (m.decay_antitone hn).trans (Nat.find_spec m.crossing_exists)

/-- 仅当记录内部实际观测到过阈采样点时，才返回以秒计的混响时间。 -/
def rt60 (m : Measurement) (rate : Frequency) : Option ℝ :=
  if m.first60 < m.samples then some (m.first60 / rate.val) else none

theorem rt60_positive (m : Measurement) (rate : Frequency) {t : ℝ} (ht : m.rt60 rate = some t) :
    0 < t := by
  unfold rt60 at ht
  split at ht
  · have he := Option.some.inj ht
    rw [← he]
    exact div_pos (by exact_mod_cast m.first60_bounds.1) rate.2
  · contradiction

def oneReflection (g : ℝ) : Measurement where
  response := echo 1 g
  samples := 2
  excited := by
    norm_num [tailEnergy, Finset.sum_range_succ, echo, impulse, tap]
    <;> positivity

theorem weak_reflection (rate : Frequency) :
    (oneReflection (1 / 1000)).rt60 rate = some (1 / rate.val) := by
  let m := oneReflection (1 / 1000)
  have hu : m.first60 ≤ 1 := (m.reached_iff 1).mp (by
    norm_num [decay, m, oneReflection, tailEnergy, Finset.sum_range_succ, echo, impulse, tap])
  have he : m.first60 = 1 := le_antisymm hu m.first60_bounds.1
  change m.rt60 rate = _
  rw [rt60, he]
  simp [m, oneReflection]

theorem truncated_reflection (rate : Frequency) : (oneReflection (1 / 2)).rt60 rate = none := by
  let m := oneReflection (1 / 2)
  have hn : ¬ m.first60 ≤ 1 := mt (m.reached_iff 1).mpr (by
    norm_num [decay, m, oneReflection, tailEnergy, Finset.sum_range_succ, echo, impulse, tap])
  have hs : m.samples = 2 := rfl
  change m.rt60 rate = _
  rw [rt60, ite_eq_right (by omega : ¬ m.first60 < m.samples)]

end Measurement

structure DiffuseRoom where
  volume : ℝ
  area : ℝ
  speed : ℝ
  volume_pos : 0 < volume
  area_pos : 0 < area
  speed_pos : 0 < speed

abbrev Absorption := {a : ℝ // a ∈ Set.Ioc (0 : ℝ) 1}

namespace DiffuseRoom

def loss (r : DiffuseRoom) (a : Absorption) : ℝ :=
  r.speed * r.area / (4 * r.volume) * a.val

theorem loss_pos (r : DiffuseRoom) (a : Absorption) : 0 < r.loss a :=
  mul_pos (div_pos (mul_pos r.speed_pos r.area_pos) (mul_pos (by norm_num) r.volume_pos)) a.2.1

def energyRatio (r : DiffuseRoom) (a : Absorption) (t : ℝ) : ℝ := Real.exp (-r.loss a * t)

def sabine (r : DiffuseRoom) (a : Absorption) : ℝ := 6 * Real.log 10 / r.loss a

theorem sabine_pos (r : DiffuseRoom) (a : Absorption) : 0 < r.sabine a :=
  div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (r.loss_pos a)

theorem sabine_decay (r : DiffuseRoom) (a : Absorption) :
    r.energyRatio a (r.sabine a) = 1 / 1000000 := by
  rw [energyRatio, sabine, neg_mul, mul_div_cancel₀ _ (r.loss_pos a).ne', Real.exp_neg]
  have h := Real.exp_nat_mul (Real.log 10) 6
  norm_num [Real.exp_log (by norm_num : (0 : ℝ) < 10)] at h
  rw [h]
  norm_num

theorem sabine_shorter (r : DiffuseRoom) {a b : Absorption} (h : a.val < b.val) :
    r.sabine b < r.sabine a := by
  apply div_lt_div_of_pos_left (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (r.loss_pos a)
  exact mul_lt_mul_of_pos_left h
    (div_pos (mul_pos r.speed_pos r.area_pos) (mul_pos (by norm_num) r.volume_pos))

end DiffuseRoom
end Musiclib.Sound
