import Syntax.Counterpoint.SpeciesEvidence

namespace Musiclib.Syntax.Counterpoint.Species
open Musiclib.Core

structure Conflict where
  rule : String
  location : Finding
  cf : List ℕ
  cp : List ℕ
  deriving DecidableEq

namespace Conflict

def interval : List ℕ → Option (ℕ × ℕ)
  | [] => none
  | i :: js => some (Window.bounds i js)

theorem interval_iff (xs : List ℕ) (a b : ℕ) :
    (∀ p ∈ interval xs, a ≤ p.1 ∧ p.2 ≤ b) ↔ ∀ i ∈ xs, a ≤ i ∧ i ≤ b := by
  cases xs <;> simp [interval, Window.bounds_iff]

def width (xs : List ℕ) := ((interval xs).map fun p ↦ p.2 + 1 - p.1).getD 0

theorem least_width (xs : List ℕ) (a b : ℕ) (h : ∀ i ∈ xs, a ≤ i ∧ i ≤ b) :
    width xs ≤ b + 1 - a := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons i js =>
    obtain ⟨hl, hr⟩ := (Window.bounds_iff i js a b).mpr h
    change (Window.bounds i js).2 + 1 - (Window.bounds i js).1 ≤ b + 1 - a
    omega

def size (w : Conflict) := width w.cf + width w.cp

def diagnostic (w : Conflict) : Violation := ⟨w.location, w.rule, .hard⟩

def single (rule : String) (f : Finding) : Conflict :=
  ⟨rule, f, f.cfIndex.toList, f.cpIndex.toList⟩

def cantus (x : CounterpointInput) (f : Finding) : Conflict :=
  ⟨"cantus-bars", f, (x.cantus.head?.map TimedEvent.index).toList ++ f.cfIndex.toList, []⟩

def bar (x : CounterpointInput) (f : Finding) : Conflict :=
  ⟨"species-rhythm", f, f.cfIndex.toList,
    ((x.slices.filter fun s ↦ some s.cf.index == f.cfIndex).map fun s ↦ s.cp.index)⟩

def localRule (rule : String) (context : Window → List Slice) (w : Window) : Conflict :=
  let support := w.center :: context w
  ⟨rule, w.center.location, support.map (fun s ↦ s.cf.index), support.map (fun s ↦ s.cp.index)⟩

def pairs (x : CounterpointInput) := (Window.faults x.slices parallelTest).map
  (localRule "parallel-perfect" (fun w ↦ w.previous.toList))

def treatmentFaults (k : Species) (x : CounterpointInput) :=
  (Window.faults x.slices (dissonanceTest k)).map
    (localRule "dissonance-treatment" (if k = .first then fun _ ↦ [] else Window.neighbors))

def all (k : Species) (x : CounterpointInput) :=
  (durationErrors x).map (single "positive-equal-duration") ++
  (cantusErrors x).map (cantus x) ++ (rhythmErrors k x).map (bar x) ++
  (endpoints x).map (single "perfect-endpoints") ++ pairs x ++ treatmentFaults k x

theorem diagnostics (k : Species) (cf cp : Voice) :
    let x := CounterpointInput.ofVoices cf cp
    (speciesRules k).inspect cf cp = (all k x).map diagnostic ++
      (leaps x).map (fun f ↦ ⟨f, "upper-leap-over-fifth", .soft 1⟩) := by
  simp [speciesRules, CounterpointRuleSet.inspect, all, pairs, treatmentFaults, parallels,
    dissonances, contextChecks_eq, List.map_map, Function.comp_def, diagnostic, localRule,
    single, cantus, bar, List.append_assoc]

theorem clear_iff (k : Species) (cf cp : Voice) :
    all k (CounterpointInput.ofVoices cf cp) = [] ↔ ValidCounterpoint (speciesRules k) cf cp := by
  rw [valid_iff]
  simp only [all, pairs, treatmentFaults, List.append_eq_nil_iff, List.map_eq_nil_iff,
    durations_iff, cantus_iff, rhythm_iff, endpoints_iff, Window.no_faults, parallel_iff,
    licensed_iff, Conforms, and_assoc]

def shortest (k : Species) (cf cp : Voice) :=
  match all k (CounterpointInput.ofVoices cf cp) with
  | [] => none
  | w :: ws => some (Window.minimize size w ws)

theorem shortest_iff (k : Species) (cf cp : Voice) :
    shortest k cf cp = none ↔ ValidCounterpoint (speciesRules k) cf cp := by
  rw [← clear_iff, shortest]
  cases all k (CounterpointInput.ofVoices cf cp) <;> simp

theorem shortest_spec {k : Species} {cf cp : Voice} {w : Conflict}
    (h : shortest k cf cp = some w) :
    let faults := all k (CounterpointInput.ofVoices cf cp)
    w ∈ faults ∧ ∀ v ∈ faults, w.size ≤ v.size := by
  dsimp only
  unfold shortest at h
  cases he : all k (CounterpointInput.ofVoices cf cp) with
  | nil => rw [he] at h; contradiction
  | cons v vs =>
    rw [he] at h
    cases Option.some.inj h
    exact Window.minimize_spec size v vs

end Conflict

namespace Example

def c4 : SpelledPitch := ⟨.C, 0, 4⟩
def c5 : SpelledPitch := ⟨.C, 0, 5⟩
def d5 : SpelledPitch := ⟨.D, 0, 5⟩
def cantus : Voice := ⟨[.note c4 2, .note ⟨.G, 0, 4⟩ 2, .note c4 2]⟩
def held : Voice := ⟨[.rest 1, .note c5 2, .note ⟨.B, 0, 4⟩ 1, .note c5 2]⟩
def struck : Voice := ⟨[.rest 1, .note c5 1, .note c5 1, .note ⟨.B, 0, 4⟩ 1, .note c5 2]⟩

def actual (cp : Voice) := CounterpointInput.ofVoices cantus cp

def surface (x : CounterpointInput) := x.slices.map fun s ↦ (s.start, s.stop, pitches s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem suspension : surface (actual held) = surface (actual struck) ∧
    (actual held).slices.map Alignment.indices = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 3)] ∧
    (actual struck).slices.map Alignment.indices = [(0, 0), (0, 1), (1, 2), (1, 3), (2, 4)] ∧
    ValidCounterpoint (speciesRules .fourth) cantus held ∧
    ¬ ValidCounterpoint (speciesRules .fourth) cantus struck ∧
    dissonances .fourth (actual struck) = [⟨2, some 1, some 2⟩] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem shortest_conflict :
    (Conflict.shortest .fourth cantus struck).map (fun w ↦
      (w.rule, Conflict.interval w.cf, Conflict.interval w.cp)) =
        some ("species-rhythm", some (0, 0), some (0, 1)) ∧
    (Conflict.treatmentFaults .fourth (actual struck)).map (fun w ↦
      (Conflict.interval w.cf, Conflict.interval w.cp)) = [(some (0, 1), some (1, 3))] := by
  constructor <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem divisions :
    let cf : Voice := ⟨[.note c4 4, .note c4 4]⟩
    let passing : Voice := ⟨[.note c5 2, .note d5 2, .note ⟨.E, 0, 5⟩ 4]⟩
    let neighbor : Voice := ⟨[.note c5 1, .note d5 1, .note c5 1, .note c5 1, .note c5 4]⟩
    let mixed : Voice := ⟨[.note c5 1, .note d5 1, .note c5 2, .note c5 4]⟩
    ValidCounterpoint (speciesRules .first) cf ⟨[.note c5 4, .note c5 4]⟩ ∧
    ValidCounterpoint (speciesRules .second) ⟨[.note c4 4, .note ⟨.E, 0, 4⟩ 4]⟩ passing ∧
    ¬ ValidCounterpoint (speciesRules .second) cf ⟨[.note c5 2, .note d5 2, .note c5 4]⟩ ∧
    ValidCounterpoint (speciesRules .third) cf neighbor ∧
    ValidCounterpoint (speciesRules .fifth) cf mixed ∧
    ¬ ValidCounterpoint (speciesRules .third) cf mixed := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Example
end Musiclib.Syntax.Counterpoint.Species
