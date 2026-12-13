import Core.Ties
import Math.Meter.Dissonance
import Mathlib.Algebra.Order.Field.Rat

namespace Musiclib.Meter.Accent
open Musiclib.Core Musiclib.Core.Sounding

def weight (ps : List Pulse) (t : Duration) : ℕ :=
  ((ps.find? fun p ↦ p.time == t).map Pulse.strength).getD 0

abbrev held (ps : List Pulse) (e : Span) (p : Pulse) :=
  e.pitch.isSome = true ∧ e.start < p.time ∧ p.time < e.stop ∧ weight ps e.start < p.strength

theorem plan_iff (m : Plan) (e : Span) (p : Pulse) : held m.pulses e p ↔ Crosses m e p := Iff.rfl

abbrev silent (minimum : ℕ) (e : Span) (p : Pulse) :=
  e.pitch = none ∧ e.start ≤ p.time ∧ p.time < e.stop ∧ minimum ≤ p.strength

theorem exclusive (ps : List Pulse) (e : Span) (p : Pulse) (n : ℕ) (h : silent n e p) :
    ¬ held ps e p := by
  intro a
  have b := a.1
  rw [h.1] at b
  cases b

def expand (k : Duration) (p : Pulse) : Pulse := ⟨k * p.time,p.strength⟩

def scale (k : Duration) (e : Span) : Span :=
  ⟨e.index,k * e.start,match e.event with
    | .rest d => .rest (k * d)
    | .note p d => .note p (k * d)⟩

theorem interval (k : Duration) (e : Span) :
    (scale k e).pitch = e.pitch ∧ (scale k e).stop = k * e.stop := by
  obtain ⟨i,t,a⟩ := e
  cases a <;> simp [scale,Span.pitch,Span.stop,Event.duration,mul_add]

variable {k : Duration} (hk : 0 < k)
include hk

theorem weight_scale (ps : List Pulse) (t : Duration) :
    weight (ps.map (expand k)) (k * t) = weight ps t := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.time = t
    · simp [weight,expand,h]
    have ne : k * p.time ≠ k * t := fun e ↦ h (mul_left_cancel₀ hk.ne' e)
    simpa [weight,expand,h,ne] using ih

theorem held_scale (ps : List Pulse) (e : Span) (p : Pulse) :
    held (ps.map (expand k)) (scale k e) (expand k p) ↔ held ps e p := by
  unfold held
  rw [(interval k e).1,(interval k e).2]
  change _ ∧ k * e.start < k * p.time ∧ k * p.time < k * e.stop ∧
    weight (ps.map (expand k)) (k * e.start) < p.strength ↔ _
  rw [mul_lt_mul_iff_right₀ hk,mul_lt_mul_iff_right₀ hk,weight_scale hk]

theorem silent_scale (n : ℕ) (e : Span) (p : Pulse) :
    silent n (scale k e) (expand k p) ↔ silent n e p := by
  unfold silent
  rw [(interval k e).1,(interval k e).2]
  change _ ∧ k * e.start ≤ k * p.time ∧ k * p.time < k * e.stop ∧ n ≤ p.strength ↔ _
  rw [mul_le_mul_iff_right₀ hk,mul_lt_mul_iff_right₀ hk]

def gains (ps : List Pulse) (e : Span) (xs : List Pulse) :=
  (xs.filter fun p ↦ decide (held ps e p)).map fun p ↦ p.strength - weight ps e.start

theorem gains_scale (ps : List Pulse) (e : Span) (xs : List Pulse) :
    gains (ps.map (expand k)) (scale k e) (xs.map (expand k)) = gains ps e xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases h : held ps e p
    · have h' := (held_scale hk ps e p).mpr h
      simp only [gains] at ih ⊢
      simp only [List.map_cons,List.filter_cons,decide_eq_true h',decide_eq_true h,ite_true,ih]
      exact congrArg (fun n ↦ (p.strength - n) :: gains ps e xs) (weight_scale hk ps e.start)
    have h' := mt (held_scale hk ps e p).mp h
    simp only [gains] at ih ⊢
    simpa only [List.map_cons,List.filter_cons,decide_eq_false h',decide_eq_false h,
      Bool.false_eq_true,ite_false] using ih

omit hk

theorem tied (m : Plan) (q : SpelledPitch) (s : Duration) (d e : Ties.Length)
    (a : ℕ) (ha : m.strength s < a) :
    let b := s + d.val
    (∀ t, Ties.Sounds q t s [.note q (d.val + e.val)] ↔
      Ties.Sounds q t s [.note q d.val,.note q e.val]) ∧
    Crosses m ⟨0,s,.note q (d.val + e.val)⟩ ⟨b,a⟩ ∧
    ¬ Crosses m ⟨0,s,.note q d.val⟩ ⟨b,a⟩ ∧ ¬ Crosses m ⟨1,b,.note q e.val⟩ ⟨b,a⟩ := by
  intro b
  refine ⟨fun t ↦ ?_,⟨rfl,lt_add_of_pos_right _ d.property,?_,ha⟩,?_,?_⟩
  · simpa [Ties.Block.collapse,Ties.Block.written,Ties.total] using
      Ties.Block.sounds (.chain q d [e]) q t s
  · exact add_lt_add_right (lt_add_of_pos_right d.val e.property) s
  · exact release_excluded _ _ _ le_rfl
  exact fun h ↦ (lt_irrefl b) h.2.1

theorem rests : silent 3 ⟨0,2,.rest 1⟩ ⟨2,3⟩ ∧ ¬ silent 3 ⟨0,2,.rest 1⟩ ⟨3,4⟩ ∧
    ¬ silent 3 ⟨0,2,.rest 1⟩ ⟨2,2⟩ := by decide +kernel

def enlarge (m : ℕ) (a : Layer) : Layer := ⟨m * a.period,m * a.phase⟩

variable {m : ℕ} (hm : 0 < m) {a b : Layer} (ha : a.Valid) (hb : b.Valid)
include hm

theorem hit_scale (x : Layer) (t : ℕ) : (enlarge m x).Hit (m * t) ↔ x.Hit t := by
  change (m * t) % (m * x.period) = m * x.phase ↔ _
  rw [Nat.mul_mod_mul_left]
  exact ⟨fun e ↦ mul_left_cancel₀ hm.ne' e,fun e ↦ congrArg (m * ·) e⟩

private theorem scaled_dvd (x y : ℕ) : m * x ∣ m * y ↔ x ∣ y := by
  constructor
  · rintro ⟨d,hd⟩
    exact ⟨d,mul_left_cancel₀ hm.ne' (hd.trans (mul_assoc m x d))⟩
  rintro ⟨d,rfl⟩
  exact ⟨d,(mul_assoc m x d).symm⟩

include ha in
theorem valid_scale : (enlarge m a).Valid := by
  have up : 1 * a.period ≤ m * a.period := Nat.mul_le_mul_right _ hm
  rw [one_mul] at up
  exact ⟨ha.1.trans up,Nat.mul_lt_mul_of_pos_left ha.2 hm⟩

include ha hb

theorem grouping_scale : Grouping (enlarge m a) (enlarge m b) ↔ Grouping a b := by
  refine and_congr (iff_of_true (valid_scale hm ha) ha)
    (and_congr (iff_of_true (valid_scale hm hb) hb) ?_)
  exact and_congr (not_congr (scaled_dvd hm a.period b.period))
    (not_congr (scaled_dvd hm b.period a.period))

theorem displacement_scale :
    Displacement (enlarge m a) (enlarge m b) ↔ Displacement a b := by
  refine and_congr (iff_of_true (valid_scale hm ha) ha)
    (and_congr (iff_of_true (valid_scale hm hb) hb) ?_)
  have eq (x y : ℕ) : m * x = m * y ↔ x = y :=
    ⟨fun h ↦ mul_left_cancel₀ hm.ne' h,fun h ↦ congrArg (m * ·) h⟩
  exact and_congr (eq a.period b.period) (not_congr (eq a.phase b.phase))

end Musiclib.Meter.Accent
