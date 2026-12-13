import Syntax.Species

namespace Musiclib.Syntax.Counterpoint.Species
open Musiclib.Core

abbrev Pure (a b : SpelledPitch) := quality a b ∈ [(0, 0), (4, 7)]

abbrev Stable (a b : SpelledPitch) :=
  quality a b ∈ [(0, 0), (2, 3), (2, 4), (4, 7), (5, 8), (5, 9)]

abbrev Step (a b : SpelledPitch) :=
  let i := Interval.between a b
  i.diatonic.natAbs = 1 ∧ (i.chromatic.natAbs = 1 ∨ i.chromatic.natAbs = 2) ∧
    i.diatonic.sign = i.chromatic.sign

theorem perfect_iff (a b : SpelledPitch) : perfect a b = true ↔ Pure a b := by
  simp [perfect, Pure]

theorem consonant_iff (a b : SpelledPitch) : consonant a b = true ↔ Stable a b := by
  simp [consonant, Stable]

theorem step_iff (a b : SpelledPitch) : step a b = true ↔ Step a b := by
  simp [step, Step, and_assoc]

abbrev Weak (s : Slice) (a b c d e : SpelledPitch) :=
  s.cf.start < s.start ∧ s.cp.start = s.start ∧ Stable a b ∧ Stable d e ∧ Step b c ∧ Step c e

abbrev Suspension (l s r : Slice) (a b c d e : SpelledPitch) :=
  l.cp.index = s.cp.index ∧ s.start = s.cf.start ∧ r.cf.index = s.cf.index ∧
    Stable a b ∧ Stable d e ∧ Step c e ∧ motion c e = -1

def Allowed (k : Species) (l s r : Slice) (a b c d e : SpelledPitch) : Prop :=
  let pass := Weak s a b c d e ∧ motion b c = motion c e
  let neighbor := Weak s a b c d e ∧ e = b
  match k with
  | .first => False
  | .second => pass
  | .third => pass ∨ neighbor
  | .fourth => Suspension l s r a b c d e
  | .fifth => pass ∨ neighbor ∨ Suspension l s r a b c d e

theorem treatment_iff (k : Species) (l s r : Slice) (a b c d e : SpelledPitch) :
    treatment k l s r a b c d e = true ↔ Allowed k l s r a b c d e := by
  cases k <;> simp [treatment, Allowed, Weak, Suspension, consonant_iff, step_iff,
    and_assoc, or_assoc]

def ExceptionAllowed (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice)
    (c : SpelledPitch) : Prop :=
  ∃ l : Slice, p = some l ∧ ∃ r : Slice, n = some r ∧
    ∃ u, pitches l = some u ∧ ∃ v, pitches r = some v ∧ Allowed k l s r u.1 u.2 c v.1 v.2

theorem exception_iff (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice)
    (c : SpelledPitch) : exceptionTest k p s n c = true ↔ ExceptionAllowed k p s n c := by
  obtain _ | l := p
  · simp [exceptionTest, ExceptionAllowed]
  obtain _ | r := n
  · simp [exceptionTest, ExceptionAllowed]
  rcases hl : pitches l with _ | ⟨a, b⟩
  · simp [exceptionTest, ExceptionAllowed, hl]
  rcases hr : pitches r with _ | ⟨d, e⟩ <;>
    simp [exceptionTest, ExceptionAllowed, treatment_iff, hl, hr]

def Licensed (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice) :=
  ∀ u, pitches s = some u → Stable u.1 u.2 ∨ ExceptionAllowed k p s n u.2

theorem licensed_iff (k : Species) (p : Option Slice) (s : Slice) (n : Option Slice) :
    dissonanceTest k p s n = false ↔ Licensed k p s n := by
  cases h : pitches s with
  | none => simp [dissonanceTest, Licensed, h]
  | some q =>
    obtain ⟨a, b⟩ := q
    have hl : Licensed k p s n ↔ Stable a b ∨ ExceptionAllowed k p s n b := by
      simp [Licensed, h]
    rw [hl, ← consonant_iff]
    cases hc : consonant a b <;> simp [dissonanceTest, h, hc, exception_iff]

theorem dissonances_iff (k : Species) (x : CounterpointInput) : dissonances k x = [] ↔
    ∀ l c r, x.slices = l ++ c :: r → Licensed k l.getLast? c r.head? := by
  simp only [dissonances, contextChecks_iff, licensed_iff]

def Parallel (p : Option Slice) (s : Slice) : Prop :=
  match p.bind pitches, pitches s with
  | some (a, b), some (c, d) =>
    Pure a b ∧ quality a b = quality c d ∧ motion a c ≠ 0 ∧ motion a c = motion b d
  | _, _ => False

theorem parallel_iff (p : Option Slice) (s : Slice) (n : Option Slice) :
    parallelTest p s n = false ↔ ¬ Parallel p s := by
  rw [Bool.eq_false_iff]
  rcases hp : p.bind pitches with _ | ⟨a, b⟩
  · simp [parallelTest, Parallel, hp]
  rcases hs : pitches s with _ | ⟨c, d⟩ <;>
    simp [parallelTest, Parallel, hp, hs, perfect_iff, and_assoc]

theorem parallels_iff (x : CounterpointInput) : parallels x = [] ↔
    ∀ l c r, x.slices = l ++ c :: r → ¬ Parallel l.getLast? c := by
  simp only [parallels, contextChecks_iff, parallel_iff]

def SmallLeap (p : Option Slice) (s : Slice) : Prop :=
  match p.bind (fun l ↦ l.cp.pitch), s.cp.pitch with
  | some a, some b => (b.chromatic - a.chromatic).natAbs ≤ 7
  | _, _ => True

theorem leap_iff (p : Option Slice) (s : Slice) (n : Option Slice) :
    leapTest p s n = false ↔ SmallLeap p s := by
  cases hp : p.bind (fun l ↦ l.cp.pitch) <;> cases hs : s.cp.pitch <;>
    simp [leapTest, SmallLeap, hp, hs]

theorem leaps_iff (x : CounterpointInput) : leaps x = [] ↔
    ∀ l c r, x.slices = l ++ c :: r → SmallLeap l.getLast? c := by
  simp only [leaps, contextChecks_iff, leap_iff]

abbrev Durations (x : CounterpointInput) :=
  (∀ e ∈ x.cantus, 0 < e.event.duration) ∧ (∀ e ∈ x.counterpoint, 0 < e.event.duration) ∧
    finish x.cantus = finish x.counterpoint ∧ 0 < finish x.cantus

theorem durations_iff (x : CounterpointInput) : durationErrors x = [] ↔ Durations x := by
  simp [durationErrors, Durations, pos_iff_ne_zero]

def Cantus (x : CounterpointInput) :=
  ∀ b ∈ x.cantus.head?.toList, ∀ e ∈ x.cantus,
    e.pitch ≠ none ∧ e.event.duration = b.event.duration

theorem cantus_iff (x : CounterpointInput) : cantusErrors x = [] ↔ Cantus x := by
  cases h : x.cantus <;> simp [cantusErrors, Cantus, h]

abbrev Opening (s : Slice) := ∀ u, pitches s = some u → Pure u.1 u.2

abbrev Closing (s : Slice) := ∀ u, pitches s = some u → quality u.1 u.2 = (0, 0)

theorem opening_iff (s : Slice) : badOpening s = false ↔ Opening s := by
  cases h : pitches s with
  | none => simp [badOpening, Opening, h]
  | some q => obtain ⟨a, b⟩ := q; simp [badOpening, Opening, h, perfect_iff]

theorem closing_iff (s : Slice) : badClosing s = false ↔ Closing s := by
  cases h : pitches s with
  | none => simp [badClosing, Closing, h]
  | some q => obtain ⟨a, b⟩ := q; simp [badClosing, Closing, h]

abbrev Endpoints (x : CounterpointInput) :=
  (∀ s ∈ (sounding x).head?.toList, Opening s) ∧ ∀ s ∈ (sounding x).getLast?.toList, Closing s

theorem endpoints_iff (x : CounterpointInput) : endpoints x = [] ↔ Endpoints x := by
  have dedup (xs : List Finding) : xs.eraseDups = [] ↔ xs = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, List.mem_eraseDups]
  have no (ss : List Slice) (test : Slice → Bool) :
      selected ss test = [] ↔ ∀ s ∈ ss, test s = false := by
    simp only [selected, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.eq_false_iff]
  rw [endpoints, dedup, List.append_eq_nil_iff, no, no]
  simp only [Endpoints, opening_iff, closing_iff]

def Conforms (k : Species) (x : CounterpointInput) :=
  Durations x ∧ Cantus x ∧ (∀ b ∈ x.cantus, Rhythm k x.cantus.length b (group x b)) ∧
  Endpoints x ∧ (∀ l c r, x.slices = l ++ c :: r → ¬ Parallel l.getLast? c) ∧
  ∀ l c r, x.slices = l ++ c :: r → Licensed k l.getLast? c r.head?

private theorem hard_iff (cf cp : Voice) (name : String) (f : CounterpointInput → List Finding)
    (rs : List CounterpointRule) : ValidCounterpoint ⟨⟨name, .hard, f⟩ :: rs⟩ cf cp ↔
      f (CounterpointInput.ofVoices cf cp) = [] ∧ ValidCounterpoint ⟨rs⟩ cf cp := by
  cases h : f (CounterpointInput.ofVoices cf cp) <;>
    simp [ValidCounterpoint, CounterpointRuleSet.inspect, h]

theorem valid_iff (k : Species) (cf cp : Voice) : ValidCounterpoint (speciesRules k) cf cp ↔
    Conforms k (CounterpointInput.ofVoices cf cp) := by
  have soft : ValidCounterpoint ⟨[⟨"upper-leap-over-fifth", .soft 1, leaps⟩]⟩ cf cp := by
    simp [ValidCounterpoint, CounterpointRuleSet.inspect, List.all_map, Function.comp_def]
  simp only [speciesRules, hard_iff, soft, and_true, durations_iff, cantus_iff, rhythm_iff,
    endpoints_iff, parallels_iff, dissonances_iff, Conforms]

end Musiclib.Syntax.Counterpoint.Species
