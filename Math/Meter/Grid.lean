import Core.Time
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Meter
open Musiclib.Core

structure Signature where
  denominatorPower : ℕ
  groups : List ℕ
  deriving DecidableEq

namespace Signature

def numerator (m : Signature) := m.groups.sum

def denominator (m : Signature) : ℕ := 2 ^ m.denominatorPower

def unit (m : Signature) : Duration := NNRat.divNat 4 m.denominator

def duration (m : Signature) : Duration := (m.numerator : Duration) * m.unit

abbrev Valid (m : Signature) := m.groups ≠ [] ∧ ∀ n ∈ m.groups, 0 < n

abbrev Simple (m : Signature) := m.groups.length ∈ [2,3,4] ∧ ∀ n ∈ m.groups, n = 1

abbrev Compound (m : Signature) := m.groups.length ∈ [2,3,4] ∧ ∀ n ∈ m.groups, n = 3

def tree (m : Signature) : BeatTree :=
  .group (m.groups.map fun n ↦ .group (List.replicate n (.beat m.unit)))

private theorem repeated (d : Duration) (n : ℕ) :
    BeatTree.forestDuration (List.replicate n (.beat d)) = (n : Duration) * d := by
  induction n with
  | zero => simp [BeatTree.forestDuration]
  | succ n ih =>
    simp [List.replicate_succ, BeatTree.forestDuration, BeatTree.duration, ih, add_mul, add_comm]

theorem duration_tree (m : Signature) : m.tree.duration = m.duration := by
  rcases m with ⟨k, gs⟩
  simp only [tree, BeatTree.duration, duration, numerator, unit, denominator]
  induction gs with
  | nil => simp [BeatTree.forestDuration]
  | cons n ns ih =>
    simp only [List.map_cons, BeatTree.forestDuration, BeatTree.duration, repeated, ih,
      List.sum_cons, Nat.cast_add, add_mul]

theorem regroup {a b : Signature} (h : a.denominatorPower = b.denominatorPower)
    (g : a.numerator = b.numerator) : a.tree.duration = b.tree.duration := by
  rw [duration_tree, duration_tree, duration, duration, g]
  simp only [unit, denominator, h]

end Signature

private def insertOnce {α : Type} [LinearOrder α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys else if y < x then y :: insertOnce x ys else y :: ys

def orderedUnique {α : Type} [LinearOrder α] (xs : List α) : List α :=
  xs.foldr insertOnce []

def common : Signature := ⟨2, [1,1,1,1]⟩
def triple : Signature := ⟨2, [1,1,1]⟩
def sixEight : Signature := ⟨3, [3,3]⟩

structure Pulse where
  time : Duration
  strength : ℕ
  deriving DecidableEq

private def groupPulses (u : Duration) (quad : Bool) (i : ℕ) (t : Duration) :
    List ℕ → List Pulse
  | [] => []
  | n :: ns =>
    let accent := if i = 0 then 4 else if quad && i == 2 then 3 else 2
    let inner : List Pulse := if n = 1 then [⟨t + u * NNRat.divNat 1 2, 1⟩] else
      (List.range (n - 1)).map fun j ↦ ⟨t + ((j : Duration) + 1) * u, 1⟩
    ⟨t, accent⟩ :: (inner ++ groupPulses u quad (i + 1) (t + (n : Duration) * u) ns)

def Signature.pulses (m : Signature) : List Pulse :=
  groupPulses m.unit (m.groups.length == 4) 0 0 m.groups

structure Bar where
  meter : Signature
  phase : Duration
  length : Duration
  deriving DecidableEq

def full (m : Signature) : Bar := ⟨m, 0, m.duration⟩

def pickup (m : Signature) (d : Duration) : Bar := ⟨m, m.duration - d, d⟩

abbrev Bar.Valid (b : Bar) :=
  b.meter.Valid ∧ 0 < b.length ∧ b.phase + b.length ≤ b.meter.duration

theorem pickup_end (m : Signature) (d : Duration) (h : d ≤ m.duration) :
    (pickup m d).phase + (pickup m d).length = m.duration := tsub_add_cancel_of_le h

def Bar.pulses (b : Bar) (start : Duration) : List Pulse :=
  b.meter.pulses.filterMap fun p ↦
    if b.phase ≤ p.time ∧ p.time < b.phase + b.length then
      some ⟨start + (p.time - b.phase), p.strength⟩
    else none

structure Plan where
  bars : List Bar
  deriving DecidableEq

namespace Plan

abbrev Valid (plan : Plan) :=
  plan.bars ≠ [] ∧ (∀ b ∈ plan.bars, b.Valid) ∧
  ∀ pair ∈ plan.bars.zip plan.bars.tail,
    pair.1.phase + pair.1.length = pair.1.meter.duration ∧ pair.2.phase = 0

def duration (plan : Plan) : Duration := (plan.bars.map Bar.length).sum

abbrev Fits (plan : Plan) (s : Score) :=
  plan.Valid ∧ s.duration = plan.duration ∧ ∀ v ∈ s.voices, ∀ e ∈ v.events, 0 < e.duration

def changes (plan : Plan) : List ℕ :=
  (List.range (plan.bars.length - 1)).filterMap fun i ↦ do
    let a ← plan.bars[i]?
    let b ← plan.bars[i+1]?
    if a.meter = b.meter then none else some (i + 1)

def start (plan : Plan) (i : ℕ) : Duration := ((plan.bars.take i).map Bar.length).sum

def barlines (plan : Plan) : List Duration :=
  (List.range (plan.bars.length - 1)).map fun i ↦ plan.start (i + 1)

def pulses (plan : Plan) : List Pulse :=
  plan.bars.zipIdx.flatMap fun pair ↦ pair.1.pulses (plan.start pair.2)

def strength (plan : Plan) (t : Duration) : ℕ :=
  ((plan.pulses.find? fun p ↦ p.time == t).map Pulse.strength).getD 0

def locate (plan : Plan) (t : Duration) : Option (ℕ × Duration) :=
  plan.bars.zipIdx.findSome? fun pair ↦
    let s := plan.start pair.2
    if s ≤ t ∧ t < s + pair.1.length then some (pair.2, pair.1.phase + (t - s)) else none

theorem duration_append (xs ys : List Bar) :
    (Plan.mk (xs ++ ys)).duration = (Plan.mk xs).duration + (Plan.mk ys).duration := by
  simp [duration]

end Plan

def bach269 : Score :=
  ⟨[⟨[.note ⟨.G,0,4⟩ 1]⟩, ⟨[.note ⟨.D,0,4⟩ 1]⟩,
    ⟨[.note ⟨.B,0,3⟩ 1]⟩, ⟨[.note ⟨.G,0,2⟩ 1]⟩]⟩

theorem bach269_pickup : (Plan.mk [pickup triple 1]).Fits bach269 ∧
    (Plan.mk [pickup triple 1]).locate 0 = some (0, 2) ∧
    (Plan.mk [pickup triple 1]).strength 0 = 2 ∧ ¬ (Plan.mk [full triple]).Fits bach269 := by
  decide +kernel

def mixed : Plan := ⟨[pickup triple 1, full triple, full sixEight, full common]⟩

set_option maxRecDepth 4096 in
theorem mixed_grid : triple.Simple ∧ sixEight.Compound ∧ triple.duration = sixEight.duration ∧
    mixed.Valid ∧ mixed.changes = [2,3] ∧ mixed.barlines = [1,4,7] ∧
    mixed.locate 4 = some (2,0) ∧ mixed.locate 11 = none ∧
    mixed.strength 2 = 2 ∧ mixed.strength 5 = 1 ∧ mixed.strength 9 = 3 ∧
    ¬ (Plan.mk [full common, pickup triple 1]).Valid ∧
    ¬ (Plan.mk [pickup triple 4]).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Meter
