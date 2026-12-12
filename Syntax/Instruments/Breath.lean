import Syntax.Instruments.Ensemble

namespace Musiclib.Syntax.Instruments.Breath
open Musiclib.Core

structure Lungs where
  capacity : Duration
  inhale : Duration

structure AirPlan where
  rate : Note → Duration
  refill : Note → Bool

def cost (p : AirPlan) (n : Note) : ℚ :=
  (p.rate n : ℚ) * ((n.stop : ℚ) - (n.start : ℚ))

def supply (l : Lungs) (p : AirPlan) (remaining : ℚ) (n : Note) : ℚ :=
  if p.refill n then (l.capacity : ℚ) else remaining

abbrev Ready (l : Lungs) (p : AirPlan) (last : Duration) (remaining : ℚ) (n : Note) :=
  last ≤ n.start ∧ n.start < n.stop ∧ 0 < p.rate n ∧
    (p.refill n = true → last + l.inhale ≤ n.start) ∧ cost p n ≤ supply l p remaining n

def run (l : Lungs) (p : AirPlan) (last : Duration) (remaining : ℚ) : List Note → Bool
  | [] => true
  | n :: ns => decide (Ready l p last remaining n) &&
      run l p n.stop (supply l p remaining n - cost p n) ns

abbrev Feasible (l : Lungs) (p : AirPlan) (v : Voice) :=
  run l p 0 l.capacity (line 0 v) = true

theorem step {l : Lungs} {p : AirPlan} {last : Duration} {r : ℚ} {n : Note} {ns : List Note} :
    run l p last r (n :: ns) = true ↔ Ready l p last r n ∧
      run l p n.stop (supply l p r n - cost p n) ns = true := by
  simp only [run, Bool.and_eq_true, decide_eq_true_eq]

theorem reserve {l : Lungs} {p : AirPlan} {last : Duration} {r : ℚ} {n : Note} {ns : List Note}
    (h : run l p last r (n :: ns) = true) : 0 ≤ supply l p r n - cost p n :=
  sub_nonneg.mpr (step.mp h).1.2.2.2.2

theorem no_refill {l : Lungs} {p : AirPlan} {last : Duration} {r : ℚ} {n : Note} {ns : List Note}
    (h : run l p last r (n :: ns) = true) (short : n.start < last + l.inhale) :
    cost p n ≤ r := by
  have ready := (step.mp h).1
  have off : ¬ p.refill n = true := fun on ↦ (not_le_of_gt short) (ready.2.2.2.1 on)
  simpa [supply, off] using ready.2.2.2.2

namespace Wind

structure Register where
  pitches : Band
  levels : Band
  rate : Duration
  deriving DecidableEq

structure Player where
  instrument : Instrument
  lungs : Lungs
  registers : List Register

structure Attack where
  register : Register
  level : ℤ
  refill : Bool

def air (plan : Note → Attack) : AirPlan :=
  ⟨fun n ↦ (plan n).register.rate, fun n ↦ (plan n).refill⟩

abbrev InRegister (p : Player) (n : Note) (a : Attack) :=
  a.register ∈ p.registers ∧ a.register.pitches.contains (p.instrument.sound n.pitch).chromatic ∧
    a.register.levels.contains a.level

abbrev Playable (p : Player) (v : Voice) (plan : Note → Attack) :=
  p.instrument.inRange v ∧ (∀ n ∈ line 0 v, InRegister p n (plan n)) ∧
  Feasible p.lungs (air plan) v

namespace Example

def low : Register := ⟨⟨50, 65⟩, ⟨1, 4⟩, 1⟩

def high : Register := ⟨⟨69, 82⟩, ⟨2, 5⟩, 2⟩

def player : Player := ⟨EnsembleExample.clarinet, ⟨2, 1⟩, [low, high]⟩

def passage (gap : List Event) : Voice :=
  ⟨[.note ⟨.C, 0, 4⟩ 2] ++ gap ++ [.note ⟨.C, 0, 5⟩ 1]⟩

def plan (takeAir : Bool) (level : ℤ) (n : Note) : Attack :=
  if n.index = 0 then ⟨low, 2, false⟩ else ⟨high, level, takeAir⟩

theorem breath_window : Playable player (passage [.rest 1]) (plan true 2) ∧
    ¬ Playable player (passage []) (plan true 2) ∧
    ¬ Playable player (passage [.rest 1]) (plan false 2) ∧
    ¬ Playable player (passage [.rest 1]) (plan true 1) := by decide +kernel

end Example
end Wind

namespace Singing

inductive Mechanism where
  | lower | upper
  deriving DecidableEq

structure Singer where
  lungs : Lungs
  pitches : Mechanism → Band
  passaggio : Band
  rate : Mechanism → Duration

structure Attack where
  mechanism : Mechanism
  accent : ℕ
  refill : Bool

structure Syllable where
  text : String
  word : ℕ
  stress : ℕ

def air (s : Singer) (plan : Note → Attack) : AirPlan :=
  ⟨fun n ↦ s.rate (plan n).mechanism, fun n ↦ (plan n).refill⟩

def Connects (s : Singer) (plan : Note → Attack) (a b : Note) : Prop :=
  a.stop = b.start → (plan a).mechanism ≠ (plan b).mechanism →
  s.passaggio.contains a.pitch.chromatic ∨ s.passaggio.contains b.pitch.chromatic

instance (s : Singer) (plan : Note → Attack) (a b : Note) : Decidable (Connects s plan a b) := by
  unfold Connects
  infer_instance

def Prosody (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ)
    (plan : Note → Attack) : Prop :=
  (line 0 v).length = lyrics.length ∧
  ∀ x ∈ (line 0 v).zip lyrics, ∀ y ∈ (line 0 v).zip lyrics,
    x.2.word = y.2.word → x.2.stress < y.2.stress →
      weight x.1.start + (plan x.1).accent < weight y.1.start + (plan y.1).accent

instance (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ) (plan : Note → Attack) :
    Decidable (Prosody v lyrics weight plan) := by
  unfold Prosody
  infer_instance

def Singable (s : Singer) (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ)
    (plan : Note → Attack) : Prop :=
  Feasible s.lungs (air s plan) v ∧
  (∀ n ∈ line 0 v, (s.pitches (plan n).mechanism).contains n.pitch.chromatic) ∧
  (∀ x ∈ (line 0 v).zip (line 0 v).tail, Connects s plan x.1 x.2) ∧
  Prosody v lyrics weight plan

instance (s : Singer) (v : Voice) (lyrics : List Syllable) (weight : Duration → ℕ)
    (plan : Note → Attack) : Decidable (Singable s v lyrics weight plan) := by
  unfold Singable
  infer_instance

theorem outside_bridge {s : Singer} {plan : Note → Attack} {a b : Note}
    (h : Connects s plan a b) (legato : a.stop = b.start)
    (ha : ¬ s.passaggio.contains a.pitch.chromatic)
    (hb : ¬ s.passaggio.contains b.pitch.chromatic) : (plan a).mechanism = (plan b).mechanism := by
  by_contra ne
  exact (h legato ne).elim ha hb

namespace Example

def singer : Singer :=
  ⟨⟨4, 1⟩, fun m ↦ if m = .lower then ⟨48, 65⟩ else ⟨64, 76⟩, ⟨64, 65⟩, fun _ ↦ 1⟩

def music : List Syllable := [⟨"mu", 0, 1⟩, ⟨"sic", 0, 0⟩]

def song (p : SpelledPitch) : Voice := ⟨[.note p 1, .note ⟨.G, 0, 4⟩ 1]⟩

def stress (late : ℕ) (n : Note) : Attack :=
  if n.index = 0 then ⟨.lower, 0, false⟩ else ⟨.upper, late, false⟩

def meter (t : Duration) : ℕ := if t = 0 then 1 else 0

theorem transition : Singable singer (song ⟨.E, 0, 4⟩) music meter (stress 0) ∧
    ¬ Singable singer (song ⟨.C, 0, 4⟩) music meter (stress 0) ∧
    ¬ Singable singer (song ⟨.E, 0, 4⟩) music meter (stress 2) := by decide +kernel

end Example
end Singing
end Musiclib.Syntax.Instruments.Breath
