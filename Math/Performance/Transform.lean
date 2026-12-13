import Math.Performance.VectorField
import Math.Performance.Breakpoints

noncomputable section
namespace Musiclib.Performance.Transform
open Groove Real

def stop (x : EventSpace) := x.2.1 + x.2.2.1

def Reattack (x y : EventSpace) := x.1 = y.1 ∧ stop x = y.2.1

theorem mapped_stop (w : ℝ → ℝ) (x : EventSpace) : stop (timing w x) = w (stop x) := by
  change w x.2.1 + (w (stop x) - w x.2.1) = w (stop x)
  ring

theorem phrase_end (w : ℝ → ℝ) (x : EventSpace) :
    stop (timing w x) = stop x ↔ w (stop x) = stop x := by rw [mapped_stop]

theorem simultaneous {w : ℝ → ℝ} (h : Function.Injective w) (x y : EventSpace) :
    (timing w x).2.1 = (timing w y).2.1 ↔ x.2.1 = y.2.1 := h.eq_iff

theorem reattack_iff {w : ℝ → ℝ} (h : Function.Injective w) (x y : EventSpace) :
    Reattack (timing w x) (timing w y) ↔ Reattack x y := by
  rw [Reattack, Reattack, mapped_stop]
  exact and_congr Iff.rfl h.eq_iff

theorem gate_reattack {x y : EventSpace} (h : Reattack x y) (hd : 0 < x.2.2.1) (t u : ℝ) :
    Reattack (articulate t x) (articulate u y) ↔ t = 0 := by
  unfold Reattack stop at h
  constructor
  · intro hp
    have eq := hp.2.trans h.2.symm
    change x.2.1 + x.2.2.1 * exp t = x.2.1 + x.2.2.1 at eq
    apply Real.exp_injective
    rw [Real.exp_zero]
    apply mul_left_cancel₀ hd.ne'
    rw [mul_one]
    exact add_left_cancel eq
  · rintro rfl
    exact ⟨h.1, by simpa only [stop, articulate, exp_zero, mul_one] using h.2⟩

theorem gate_end {w : ℝ → ℝ} (hw : StrictMono w) {x : EventSpace} (hx : 0 < x.2.2.1)
    (t : ℝ) : stop (articulate t (timing w x)) = stop x ↔
      exp t = (stop x - w x.2.1) / (w (stop x) - w x.2.1) := by
  have pos : 0 < w (stop x) - w x.2.1 := duration_positive (x := x) hw hx
  rw [eq_div_iff pos.ne']
  change w x.2.1 + (w (stop x) - w x.2.1) * exp t = stop x ↔ _
  constructor <;> intro h <;> linarith

theorem timing_comp (f g : ℝ → ℝ) (x : EventSpace) :
    timing g (timing f x) = timing (g ∘ f) x := by
  have h := mapped_stop f x
  unfold stop at h
  simp only [timing] at h
  simp only [timing, Function.comp_apply, h]

theorem timing_commute_iff (f g : ℝ → ℝ) :
    Function.Commute (timing f) (timing g) ↔ Function.Commute f g := by
  constructor
  · intro h a
    exact congrArg (fun x : EventSpace ↦ x.2.1) (h (60, a, 1, 0))
  · intro h x
    rw [timing_comp, timing_comp, show f ∘ g = g ∘ f from funext h]

theorem gate_order (w : ℝ → ℝ) (t : ℝ) (x : EventSpace) :
    timing w (articulate t x) = articulate t (timing w x) ↔
      w (x.2.1 + x.2.2.1 * exp t) - w x.2.1 = (w (stop x) - w x.2.1) * exp t := by
  simp [timing, articulate, stop]

theorem affine_gate (w : ℝ → ℝ) (t : ℝ) (x : EventSpace) (a b : ℝ)
    (hs : w x.2.1 = a * x.2.1 + b) (he : w (stop x) = a * stop x + b)
    (hg : w (stop (articulate t x)) = a * stop (articulate t x) + b) :
    timing w (articulate t x) = articulate t (timing w x) := by
  rw [gate_order, he, hs]
  change w (x.2.1 + x.2.2.1 * exp t) = a * (x.2.1 + x.2.2.1 * exp t) + b at hg
  rw [hg, stop]
  ring

theorem crescendo_order (w : ℝ → ℝ) (t : ℝ) (x : EventSpace) :
    crescendo t (timing w x) = timing w (crescendo t x) ↔ t = 0 ∨ w x.2.1 = x.2.1 := by
  constructor
  · intro h
    have e := coupled_difference w t x
    change (crescendo t (timing w x)).2.2.2 - (timing w (crescendo t x)).2.2.2 = _ at e
    rw [h, sub_self] at e
    simpa only [mul_eq_zero, sub_eq_zero] using e.symm
  · rintro (rfl | h)
    · simp [crescendo]
    · simp [crescendo, timing, h]

theorem ratio (r : Ratio) : (splitPoint r).val / (1 - (splitPoint r).val) = r.val := by
  have hr := zero_lt_one.trans_le r.2.1
  rw [div_eq_iff (sub_pos.mpr (splitPoint r).2.2).ne']
  simp only [splitPoint]
  field_simp
  ring

theorem ticks (p : ℕ) :
    let x : ℝ := (p % 960 : ℕ) / (960 : ℝ)
    x / (1 - x) = ((p % 960 : ℕ) : ℝ) / (960 - ((p % 960 : ℕ) : ℝ)) := by
  dsimp only
  rw [div_div]
  congr 1
  ring

theorem two_marks :
    let g := Grid.cut straight (.cut straight .nil)
    let h := Grid.cut (splitPoint triplet) (.cut straight .nil)
    [1 / 2, 3 / 4].map (Grid.phase g h) = [2 / 3, 5 / 6] := by
  have e := Grid.map_marks (.cut straight (.cut straight .nil))
    (.cut (splitPoint triplet) (.cut straight .nil))
  norm_num [Grid.marks, Grid.place, straight, splitPoint, triplet] at e ⊢
  exact e

theorem end_beat (r : Ratio) (p : Tempo) (i : ℤ) :
    swing r (p.warp i) = i ∧ p.warp (swing r i) = i ↔ p.warp i = i := by
  rw [swing_beat]
  exact ⟨And.right, fun h ↦ ⟨by rw [h, swing_beat], h⟩⟩

theorem short_triplet :
    let x : EventSpace := (60, 0, 1, 0)
    let t := log (1 / 2)
    (timing (swing triplet) (articulate t x)).2.2.1 = 2 / 3 ∧
    (articulate t (timing (swing triplet) x)).2.2.1 = 1 / 2 := by
  have z : swing triplet 0 = 0 := by simpa using swing_beat triplet 0
  have o : swing triplet 1 = 1 := by simpa using swing_beat triplet 1
  simp only [timing, articulate, exp_log (show (0 : ℝ) < 1 / 2 by norm_num),
    zero_add, one_mul, z, o, sub_zero, triplet_offbeat, and_self]

theorem rubato_swing :
    ¬ Function.Commute (timing Tempo.periodic.warp) (timing (swing triplet)) := by
  rw [timing_commute_iff]
  intro h
  have eq := h (1 / 2)
  have half : Tempo.wave (1 / 2) = 1 / 2 := by
    rw [Tempo.wave, show 2 * π * (1 / 2) = π by ring, sin_pi, zero_div, add_zero]
  change Tempo.wave (swing triplet (1 / 2)) = swing triplet (Tempo.wave (1 / 2)) at eq
  rw [half, triplet_offbeat, Tempo.wave, show 2 * π * (2 / 3) = π / 3 + π by ring,
    sin_add_pi] at eq
  have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < π / 3 by positivity) (by linarith [pi_pos])
  have hn := div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (show 0 < 4 * π by positivity)
  linarith

end Musiclib.Performance.Transform
