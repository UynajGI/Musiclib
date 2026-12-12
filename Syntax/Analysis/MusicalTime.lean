import Syntax.IndexedReduction
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Analysis.MusicalTime
open Musiclib.Core Musiclib.Syntax.Schenker

abbrev Whole (law : SpelledPitch → SpelledPitch → Prop) (v : Voice) : Prop :=
  ∀ a ∈ references v, ∀ b ∈ references v, law a.pitch b.pitch

abbrev Directed (relation : SpelledPitch → SpelledPitch → Prop) (v : Voice) : Prop :=
  (references v).Pairwise fun a b ↦ relation a.pitch b.pitch

theorem whole_of_inclusion {v w : Voice} {law : SpelledPitch → SpelledPitch → Prop}
    (h : Whole law v) (hw : ∀ x ∈ references w, ∃ y ∈ references v, y.pitch = x.pitch) :
    Whole law w := by
  intro a ha b hb
  obtain ⟨x, hx, ex⟩ := hw a ha
  obtain ⟨y, hy, ey⟩ := hw b hb
  rw [← ex, ← ey]
  exact h x hx y hy

theorem whole_invariant {v w : Voice} (law : SpelledPitch → SpelledPitch → Prop)
    (hp : ((references v).map NoteRef.pitch).Perm ((references w).map NoteRef.pitch)) :
    Whole law v ↔ Whole law w := by
  constructor
  · intro h
    apply whole_of_inclusion h
    intro x hx
    exact List.mem_map.mp (hp.mem_iff.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · intro h
    apply whole_of_inclusion h
    intro x hx
    exact List.mem_map.mp (hp.mem_iff.mp (List.mem_map.mpr ⟨x, hx, rfl⟩))

def atPulse (v : Voice) (step : Duration) (n : ℕ) : List SpelledPitch :=
  let t := n * step
  (timeline v).filterMap fun e ↦ if e.start ≤ t ∧ t < e.stop then e.pitch else none

abbrev Cyclic (v : Voice) (step : Duration) (period horizon : ℕ) : Prop :=
  0 < step ∧ 0 < period ∧ period * 2 ≤ horizon ∧
  horizon * step ≤ Voice.elapsed v.events ∧
  ∀ n ∈ List.range horizon, atPulse v step n = atPulse v step (n % period)

abbrev PhaseReturn (period shift : ℕ) : Prop :=
  ∀ n : ℕ, (n + shift) % period = n % period

theorem return_iff (p k : ℕ) : PhaseReturn p k ↔ p ∣ k := by
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    simpa using h 0
  · intro h n
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]

theorem simultaneous_return (p q k : ℕ) :
    PhaseReturn p k ∧ PhaseReturn q k ↔ Nat.lcm p q ∣ k := by
  rw [return_iff, return_iff]
  exact ⟨fun h ↦ Nat.lcm_dvd h.1 h.2, fun h ↦
    ⟨dvd_trans (Nat.dvd_lcm_left p q) h, dvd_trans (Nat.dvd_lcm_right p q) h⟩⟩

theorem sample_return {v : Voice} {d : Duration} {p horizon k n : ℕ}
    (hc : Cyclic v d p horizon) (hk : PhaseReturn p k) (hn : n + k < horizon) :
    atPulse v d (n + k) = atPulse v d n := by
  have eq := hc.2.2.2.2
  exact (eq _ (List.mem_range.mpr hn)).trans
    ((congrArg (atPulse v d) (hk n)).trans (eq n (List.mem_range.mpr (by omega))).symm)

abbrev Coexisting (s : Score) (a b : Voice) (d : Duration) (p q horizon : ℕ) : Prop :=
  a ∈ s.voices ∧ b ∈ s.voices ∧ a ≠ b ∧ p ≠ q ∧ Cyclic a d p horizon ∧ Cyclic b d q horizon

theorem joint_sample_return {s : Score} {a b : Voice} {d : Duration} {p q n horizon : ℕ}
    (h : Coexisting s a b d p q horizon) (hn : n + Nat.lcm p q < horizon) :
    (atPulse a d (n + Nat.lcm p q), atPulse b d (n + Nat.lcm p q)) =
    (atPulse a d n, atPulse b d n) := by
  obtain ⟨ha, hb⟩ := (simultaneous_return p q _).mpr (dvd_refl (Nat.lcm p q))
  exact Prod.ext (sample_return h.2.2.2.2.1 ha hn) (sample_return h.2.2.2.2.2 hb hn)

namespace Example

private def c : SpelledPitch := ⟨.C, 0, 4⟩
private def d : SpelledPitch := ⟨.D, 0, 4⟩
private def e : SpelledPitch := ⟨.E, 0, 4⟩
private def g : SpelledPitch := ⟨.G, 0, 3⟩
private def a : SpelledPitch := ⟨.A, 0, 3⟩

def rise : Voice := ⟨[.note c 1, .note d 1, .note e 1]⟩
def turn : Voice := ⟨[.note c 1, .note e 1, .note d 1]⟩

abbrev Compact (x y : SpelledPitch) := (x.chromatic - y.chromatic).natAbs ≤ 4
abbrev Rising (x y : SpelledPitch) := x.chromatic < y.chromatic

theorem order_and_register : Whole Compact rise ∧ Whole Compact turn ∧ Directed Rising rise ∧
    ¬ Directed Rising turn := by decide +kernel

def two : Voice := ⟨[c, d, c, d, c, d, c, d].map fun x ↦ .note x 1⟩
def three : Voice := ⟨[.note g 2, .note a 1, .note g 2, .note a 1, .note g 2, .note a 1]⟩
def pair : Score := ⟨[two, three]⟩

theorem two_against_three : Coexisting pair two three 1 2 3 8 := by decide +kernel

theorem return_at_seven : (atPulse two 1 7, atPulse three 1 7) =
    (atPulse two 1 1, atPulse three 1 1) := by
  have back := joint_sample_return (n := 1) two_against_three (by decide)
  have tick : 1 + Nat.lcm 2 3 = 7 := by decide
  rw [tick] at back
  exact back

theorem mismatch : ¬ Cyclic three 1 2 8 ∧ ¬ Cyclic two 1 3 8 := by decide +kernel

theorem different_directions : Directed Rising rise ∧
    Directed (fun x y ↦ y.chromatic < x.chromatic) ⟨[.note e 1, .note d 1, .note c 1]⟩ := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.MusicalTime
