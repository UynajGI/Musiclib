import Math.Meter.Analysis

namespace Musiclib.Meter
open Musiclib.Core

structure Layer where
  period : ℕ
  phase : ℕ
  deriving DecidableEq

abbrev Layer.Valid (a : Layer) := 2 ≤ a.period ∧ a.phase < a.period

abbrev Layer.Hit (a : Layer) (n : ℕ) := n % a.period = a.phase

abbrev Displacement (a b : Layer) :=
  a.Valid ∧ b.Valid ∧ a.period = b.period ∧ a.phase ≠ b.phase

abbrev Grouping (a b : Layer) :=
  a.Valid ∧ b.Valid ∧ ¬ a.period ∣ b.period ∧ ¬ b.period ∣ a.period

theorem disjoint_hits {a b : Layer} (d : Displacement a b) (n : ℕ) (h : a.Hit n) :
    ¬ b.Hit n := by
  intro k
  apply d.2.2.2
  exact h.symm.trans ((congrArg (n % ·) d.2.2.1).trans k)

theorem periodic_inclusion (a b : ℕ) :
    b ∣ a ↔ ∀ n, (Layer.mk a 0).Hit n → (Layer.mk b 0).Hit n := by
  constructor
  · intro h n hn
    exact Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.dvd_of_mod_eq_zero hn))
  · intro h
    exact Nat.dvd_of_mod_eq_zero (h a (Nat.mod_self a))

theorem grouping_iff (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Grouping ⟨a,0⟩ ⟨b,0⟩ ↔
      (¬ ∀ n, (Layer.mk b 0).Hit n → (Layer.mk a 0).Hit n) ∧
      (¬ ∀ n, (Layer.mk a 0).Hit n → (Layer.mk b 0).Hit n) := by
  rw [← periodic_inclusion, ← periodic_inclusion]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨ha, by change 0 < a; omega⟩, ⟨hb, by change 0 < b; omega⟩, h⟩⟩

theorem exclusive {a b : Layer} (h : Displacement a b) : ¬ Grouping a b := by
  intro g
  apply g.2.2.1
  rw [h.2.2.1]

structure Window where
  start : Duration
  quantum : Duration
  ticks : ℕ

def Window.time (w : Window) (i : ℕ) : Duration := w.start + (i : Duration) * w.quantum

def Window.attacks (w : Window) (v : Voice) : List Duration :=
  (spans v).filterMap fun e ↦
    if e.pitch.isSome ∧ w.start ≤ e.start ∧ e.start < w.time w.ticks then some e.start else none

def Layer.pattern (a : Layer) (w : Window) : List Duration :=
  ((List.range w.ticks).filter fun n ↦ decide (a.Hit n)).map w.time

abbrev Layer.Realized (a : Layer) (w : Window) (v : Voice) :=
  a.Valid ∧ 0 < w.quantum ∧ w.time w.ticks ≤ Voice.elapsed v.events ∧
  (∀ e ∈ v.events, 0 < e.duration) ∧ 2 ≤ (a.pattern w).length ∧ w.attacks v = a.pattern w

def clash (s : Score) (w : Window) (i j : ℕ) (a b : Layer) : Bool :=
  match s.voices[i]?, s.voices[j]? with
  | some v, some u => decide (i ≠ j ∧ a.Realized w v ∧ b.Realized w u ∧
      (Displacement a b ∨ Grouping a b))
  | _, _ => false

private def six : Window := ⟨0,1,6⟩
private def two : Voice := ⟨[.note ⟨.C,0,3⟩ 2, .note ⟨.D,0,3⟩ 2, .note ⟨.E,0,3⟩ 2]⟩
private def three : Voice := ⟨[.note ⟨.G,0,4⟩ 3, .note ⟨.A,0,4⟩ 3]⟩
private def late : Voice :=
  ⟨[.rest 1, .note ⟨.G,0,4⟩ 2, .note ⟨.A,0,4⟩ 2, .note ⟨.B,0,4⟩ 1]⟩

theorem layer_examples : Grouping ⟨3,0⟩ ⟨2,0⟩ ∧ Displacement ⟨2,0⟩ ⟨2,1⟩ ∧
    ¬ Grouping ⟨4,0⟩ ⟨2,0⟩ ∧ ¬ Displacement ⟨2,0⟩ ⟨2,2⟩ ∧
    clash ⟨[two,three]⟩ six 0 1 ⟨2,0⟩ ⟨3,0⟩ = true ∧
    clash ⟨[two,late]⟩ six 0 1 ⟨2,0⟩ ⟨2,1⟩ = true ∧
    clash ⟨[two,three]⟩ six 0 1 ⟨2,0⟩ ⟨2,1⟩ = false ∧
    clash ⟨[two,two]⟩ six 0 1 ⟨2,0⟩ ⟨2,0⟩ = false ∧
    clash ⟨[two,three]⟩ ⟨0,1,3⟩ 0 1 ⟨2,0⟩ ⟨3,0⟩ = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Meter
