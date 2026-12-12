import Syntax.RuleSet
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Analysis.GTTM
open Musiclib.Core

structure Attack where
  tick : ℕ
  length : ℕ
  bass : SpelledPitch
  melody : SpelledPitch
  root : PitchClass12
  deriving DecidableEq

def soundingEvents (v : Voice) : List (Duration × Duration × SpelledPitch) :=
  (timeline v).filterMap fun e ↦ e.pitch.map fun p ↦ (e.start, e.event.duration, p)

def project (pulse : Duration) (part : Attack → SpelledPitch) (a : Attack) :
    Duration × Duration × SpelledPitch := (a.tick * pulse, a.length * pulse, part a)

abbrev Matches (pulse : Duration) (b u : Voice) (xs : List Attack) : Prop :=
  0 < pulse ∧ xs.Pairwise (fun x y ↦ x.tick < y.tick) ∧
  (∀ x ∈ xs, 0 < x.length) ∧
  xs.map (project pulse Attack.bass) = soundingEvents b ∧
  xs.map (project pulse Attack.melody) = soundingEvents u

theorem matched_pair {d : Duration} {b u : Voice} {xs : List Attack} (h : Matches d b u xs)
    {a : Attack} (ha : a ∈ xs) :
    project d Attack.bass a ∈ soundingEvents b ∧ project d Attack.melody a ∈ soundingEvents u := by
  rw [← h.2.2.2.1, ← h.2.2.2.2]
  exact ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

inductive Group where
  | block (first : Attack) (rest : List Attack)
  | split (left right : Group)

def Group.events : Group → List Attack
  | .block a xs => a :: xs
  | .split l r => l.events ++ r.events

def Group.parts : Group → List (List Attack)
  | .block a xs => [a :: xs]
  | .split l r => (l.events ++ r.events) :: (l.parts ++ r.parts)

theorem Group.nonempty (g : Group) : g.events ≠ [] := by
  induction g with
  | block => simp [events]
  | split _ _ hl _ => simp [events, hl]

theorem Group.whole (g : Group) : g.events ∈ g.parts := by
  cases g <;> simp [events, parts]

theorem Group.contiguous (g : Group) {xs : List Attack} (hx : xs ∈ g.parts) :
    ∃ before after, g.events = before ++ xs ++ after := by
  induction g with
  | block a rest =>
    have he : xs = a :: rest := by simpa [parts] using hx
    exact ⟨[], [], by simp [events, he]⟩
  | split l r hl hr =>
    rw [parts, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h | h
    · exact ⟨[], [], by simp [events]⟩
    · obtain ⟨p, q, hq⟩ := hl h
      exact ⟨p, q ++ r.events, by simp [events, hq, List.append_assoc]⟩
    · obtain ⟨p, q, hq⟩ := hr h
      exact ⟨l.events ++ p, q, by simp [events, hq, List.append_assoc]⟩

def silence (a b : Attack) : ℕ := b.tick - (a.tick + a.length)
def onsetDistance (a b : Attack) : ℕ := b.tick - a.tick
def registerDistance (a b : Attack) : ℕ := (b.melody.chromatic - a.melody.chromatic).natAbs

abbrev LocalMaximum (distance : Attack → Attack → ℕ) (a b c d : Attack) : Prop :=
  distance a b < distance b c ∧ distance c d < distance b c

abbrev BoundaryCue (a b c d : Attack) : Prop :=
  LocalMaximum silence a b c d ∨ LocalMaximum onsetDistance a b c d ∨
  LocalMaximum registerDistance a b c d ∨
  (a.length = b.length ∧ b.length ≠ c.length ∧ c.length = d.length)

theorem equal_spacing {f : Attack → Attack → ℕ} {a b c d : Attack}
    (h : f a b = f b c) : ¬ LocalMaximum f a b c d := by
  intro hm
  exact (ne_of_lt hm.1) h

inductive Meter where
  | pulse
  | duple (finer : Meter)
  | triple (finer : Meter)
  deriving DecidableEq

def Meter.stride : Meter → ℕ
  | .pulse => 1
  | .duple m => m.stride * 2
  | .triple m => m.stride * 3

def Meter.level : Meter → ℕ
  | .pulse => 0
  | .duple m | .triple m => m.level + 1

def Meter.strength : Meter → ℕ → ℕ
  | .pulse, _ => 0
  | .duple m, n => if m.duple.stride ∣ n then m.level + 1 else m.strength n
  | .triple m, n => if m.triple.stride ∣ n then m.level + 1 else m.strength n

theorem Meter.stride_pos (m : Meter) : 0 < m.stride := by
  induction m <;> simp [stride] <;> omega

theorem Meter.nesting (m : Meter) {n : ℕ}
    (h : m.duple.stride ∣ n ∨ m.triple.stride ∣ n) : m.stride ∣ n := by
  rcases h with h | h
  · exact dvd_trans (dvd_mul_right m.stride 2) h
  · exact dvd_trans (dvd_mul_right m.stride 3) h

theorem Meter.max_strength (m : Meter) (n : ℕ) : m.strength n ≤ m.level := by
  induction m with
  | pulse => exact Nat.le_refl _
  | duple m ih | triple m ih => simp only [strength, level]; split <;> omega

theorem Meter.strong_iff (m : Meter) (n : ℕ) : m.strength n = m.level ↔ m.stride ∣ n := by
  cases m with
  | pulse => simp [stride, strength, level]
  | duple m | triple m =>
    have bound := m.max_strength n
    simp only [strength, level]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by omega) (by assumption)

abbrev StressedLonger (m : Meter) (a b : Attack) : Prop :=
  b.length < a.length ∧ m.strength b.tick < m.strength a.tick

namespace Example

def opening : Attack := ⟨0, 1, ⟨.C, 0, 3⟩, ⟨.E, 0, 4⟩, 0⟩
def inversion : Attack := ⟨1, 1, ⟨.E, 0, 3⟩, ⟨.G, 0, 4⟩, 0⟩
def dominant : Attack := ⟨3, 1, ⟨.G, 0, 3⟩, ⟨.D, 0, 4⟩, 7⟩
def closing : Attack := ⟨4, 2, ⟨.C, 0, 3⟩, ⟨.C, 0, 4⟩, 0⟩
def phrase := Group.split (.block opening [inversion]) (.block dominant [closing])
def bass : Voice := ⟨[.note ⟨.C, 0, 3⟩ 1, .note ⟨.E, 0, 3⟩ 1, .rest 1,
  .note ⟨.G, 0, 3⟩ 1, .note ⟨.C, 0, 3⟩ 2]⟩
def upper : Voice := ⟨[.note ⟨.E, 0, 4⟩ 1, .note ⟨.G, 0, 4⟩ 1, .rest 1,
  .note ⟨.D, 0, 4⟩ 1, .note ⟨.C, 0, 4⟩ 2]⟩
def commonTime := Meter.duple (.duple .pulse)

theorem score_match : Matches 1 bass upper phrase.events := by decide +kernel

theorem rejects_early_dominant : ¬ Matches 1 bass upper
    [opening, inversion, {dominant with tick := 2}, closing] := by decide +kernel

theorem rest_boundary : BoundaryCue opening inversion dominant closing ∧
    LocalMaximum silence opening inversion dominant closing := by decide

theorem equal_gaps : ¬ LocalMaximum silence opening inversion
    {dominant with tick := 2} {closing with tick := 3} := by decide

theorem long_arrival : StressedLonger commonTime closing dominant ∧
    ¬ StressedLonger (.triple .pulse) closing dominant := by decide

end Example
end Musiclib.Syntax.Analysis.GTTM
