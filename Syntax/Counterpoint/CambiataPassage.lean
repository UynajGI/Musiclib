import Syntax.Counterpoint.Cambiata

namespace Musiclib.Syntax.Counterpoint.Species.Cambiata
open Musiclib.Core

private def notes (l s r t u : Slice) := do
  let (cf, a) ← pitches l
  let (_, b) ← pitches s
  let (_, c) ← pitches r
  let (_, d) ← pitches t
  let (next, e) ← pitches u
  return (cf, next, a, b, c, d, e)

private def onsetsTest (l s r t u : Slice) (cf next a b c d e : SpelledPitch) : Bool :=
  regular 4 l.cf [l, s, r, t] && decide (s.cf = l.cf ∧ r.cf = l.cf ∧ t.cf = l.cf ∧
    l.start = l.cf.start ∧ l.stop = s.start ∧ s.stop = r.start ∧ r.stop = t.start ∧
    t.stop = l.cf.stop ∧ l.cf.stop = u.cf.start ∧ u.start = u.cf.start ∧
    u.cp.start = u.start ∧ 0 < l.cf.event.duration ∧ pitches l = some (cf, a) ∧
    pitches s = some (cf, b) ∧ pitches r = some (cf, c) ∧ pitches t = some (cf, d) ∧
    pitches u = some (next, e))

private theorem onsetsTest_iff (l s r t u : Slice) (cf next a b c d e : SpelledPitch) :
    onsetsTest l s r t u cf next a b c d e = true ↔ Onsets l s r t u cf next a b c d e := by
  simp [onsetsTest, Onsets, regular_iff, and_assoc]

private def thirdTest (b c : SpelledPitch) : Bool :=
  let i := Interval.between b c
  i.diatonic.natAbs == 2 && decide (i.diatonic.sign = i.chromatic.sign)

private def figureTest (dir : ℤ) (cf next a b c d e : SpelledPitch) : Bool :=
  decide (dir = -1 ∨ dir = 1) && consonant cf a && !consonant cf b &&
    consonant cf c && consonant next e && step a b && thirdTest b c && step c d &&
    step d e && decide (motion a b = dir) && decide (motion b c = dir) &&
    decide (motion c d = -dir) && decide (motion d e = -dir)

private theorem thirdTest_iff (b c : SpelledPitch) : thirdTest b c = true ↔ Third b c := by
  simp [thirdTest, Third]

private theorem unstableTest_iff (a b : SpelledPitch) :
    (!consonant a b) = true ↔ ¬ Stable a b := by
  rw [← consonant_iff a b]
  cases consonant a b <;> decide

private theorem figureTest_iff (dir : ℤ) (cf next a b c d e : SpelledPitch) :
    figureTest dir cf next a b c d e = true ↔ Figure dir cf next a b c d e := by
  unfold figureTest Figure
  simp only [Bool.and_eq_true, decide_eq_true_eq, consonant_iff, unstableTest_iff, step_iff,
    thirdTest_iff, and_assoc]

def accepts (l s r t u : Slice) : Bool :=
  match notes l s r t u with
  | none => false
  | some (cf, next, a, b, c, d, e) =>
    onsetsTest l s r t u cf next a b c d e &&
      (figureTest (-1) cf next a b c d e || figureTest 1 cf next a b c d e)

theorem accepts_iff (l s r t u : Slice) : accepts l s r t u = true ↔ Licensed l s r t u := by
  unfold accepts
  constructor
  · split
    · simp
    · rename_i cf next a b c d e _
      simp only [Bool.and_eq_true, onsetsTest_iff, Bool.or_eq_true, figureTest_iff]
      rintro ⟨h, hdir | hdir⟩
      · exact ⟨-1, cf, next, a, b, c, d, e, h, hdir⟩
      exact ⟨1, cf, next, a, b, c, d, e, h, hdir⟩
  rintro ⟨dir, cf, next, a, b, c, d, e, h, hf⟩
  have hn : notes l s r t u = some (cf, next, a, b, c, d, e) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl, hs, hr, ht, hu⟩ := h
    simp [notes, hl, hs, hr, ht, hu]
  simp only [hn, Bool.and_eq_true, onsetsTest_iff, Bool.or_eq_true, figureTest_iff]
  refine ⟨h, ?_⟩
  rcases hf.1 with rfl | rfl
  · exact Or.inl hf
  exact Or.inr hf

def Covered (p : Option Slice) (s : Slice) (xs : List Slice) : Prop :=
  match p, xs with
  | some l, r :: t :: u :: _ => Licensed l s r t u
  | _, _ => False

private def covered (p : Option Slice) (s : Slice) (xs : List Slice) : Bool :=
  match p, xs with
  | some l, r :: t :: u :: _ => accepts l s r t u
  | _, _ => false

private theorem covered_iff (p : Option Slice) (s : Slice) (xs : List Slice) :
    covered p s xs = true ↔ Covered p s xs := by
  unfold covered Covered
  split <;> simp_all [accepts_iff]

theorem covered_excludes_old {p : Option Slice} {s : Slice} {xs : List Slice}
    (h : Covered p s xs) : ¬ Species.Licensed .third p s xs.head? := by
  unfold Covered at h
  split at h
  · rename_i l r t u rest
    obtain ⟨dir, cf, next, a, b, c, d, e, ho, hf⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl, hs, hr, _, _⟩ := ho
    rw [← licensed_iff]
    have hn := no_treatment hf l s r
    have hd : ¬ Stable cf b := hf.2.2.1
    simp [dissonanceTest, hs, exceptionTest, hl, hr, consonant_iff, hd, hn]
  contradiction

def scan (p : Option Slice) : List Slice → List Finding
  | [] => []
  | s :: xs =>
    let tail := scan (some s) xs
    if dissonanceTest .third p s xs.head? && !covered p s xs then s.location :: tail else tail

private theorem scan_iff (p : Option Slice) (xs : List Slice) :
    scan p xs = [] ↔ ∀ l s r, xs = l ++ s :: r →
      Species.Licensed .third (Window.prior p l) s r.head? ∨ Covered (Window.prior p l) s r := by
  induction xs generalizing p with
  | nil => simp [scan]
  | cons x xs ih =>
    have step : scan p (x :: xs) = [] ↔
        (Species.Licensed .third p x xs.head? ∨ Covered p x xs) ∧ scan (some x) xs = [] := by
      rw [← licensed_iff, ← covered_iff, scan]
      cases dissonanceTest .third p x xs.head? <;> cases covered p x xs <;> simp
    rw [step, ih]
    constructor
    · rintro ⟨hx, ht⟩ (_ | ⟨a, l⟩) s r h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hx
      obtain ⟨rfl, he⟩ := List.cons.inj h
      exact ht l s r he
    intro h
    exact ⟨h [] x xs rfl, fun l s r he ↦ h (x :: l) s r (congrArg (x :: ·) he)⟩

def violations (x : CounterpointInput) := scan none x.slices

theorem violations_iff (x : CounterpointInput) : violations x = [] ↔
    ∀ l s r, x.slices = l ++ s :: r →
      Species.Licensed .third l.getLast? s r.head? ∨ Covered l.getLast? s r := by
  rw [violations, scan_iff]
  have hp (l : List Slice) : Window.prior none l = l.getLast? := by
    rw [Window.prior_eq]
    cases l.getLast? <;> rfl
  simp only [hp]

theorem keeps_old (x : CounterpointInput) (h : dissonances .third x = []) : violations x = [] :=
  (violations_iff x).mpr fun l s r he ↦ Or.inl ((dissonances_iff .third x).mp h l s r he)

theorem old_iff_uncovered (x : CounterpointInput) (h : violations x = []) :
    dissonances .third x = [] ↔ ∀ l s r, x.slices = l ++ s :: r → ¬ Covered l.getLast? s r := by
  rw [dissonances_iff]
  constructor
  · exact fun ho l s r he hc ↦ covered_excludes_old hc (ho l s r he)
  exact fun hu l s r he ↦ ((violations_iff x).mp h l s r he).resolve_right (hu l s r he)

def rules : CounterpointRuleSet := ⟨[
  ⟨"positive-equal-duration", .hard, durationErrors⟩,
  ⟨"cantus-bars", .hard, cantusErrors⟩,
  ⟨"species-rhythm", .hard, rhythmErrors .third⟩,
  ⟨"perfect-endpoints", .hard, endpoints⟩,
  ⟨"parallel-perfect", .hard, parallels⟩,
  ⟨"dissonance-with-cambiata", .hard, violations⟩,
  ⟨"upper-leap-over-fifth", .soft 1, leaps⟩]⟩

def Passage (x : CounterpointInput) :=
  Durations x ∧ Cantus x ∧ (∀ b ∈ x.cantus, Rhythm .third x.cantus.length b (group x b)) ∧
  Endpoints x ∧ (∀ l s r, x.slices = l ++ s :: r → ¬ Parallel l.getLast? s) ∧
  ∀ l s r, x.slices = l ++ s :: r →
    Species.Licensed .third l.getLast? s r.head? ∨ Covered l.getLast? s r

theorem passage_iff (cf cp : Voice) :
    ValidCounterpoint rules cf cp ↔ Passage (CounterpointInput.ofVoices cf cp) := by
  have hard (name : String) (f : CounterpointInput → List Finding) (rs : List CounterpointRule) :
      ValidCounterpoint ⟨⟨name, .hard, f⟩ :: rs⟩ cf cp ↔
        f (CounterpointInput.ofVoices cf cp) = [] ∧ ValidCounterpoint ⟨rs⟩ cf cp := by
    cases h : f (CounterpointInput.ofVoices cf cp) <;>
      simp [ValidCounterpoint, CounterpointRuleSet.inspect, h]
  have soft : ValidCounterpoint ⟨[⟨"upper-leap-over-fifth", .soft 1, leaps⟩]⟩ cf cp := by
    simp [ValidCounterpoint, CounterpointRuleSet.inspect, List.all_map, Function.comp_def]
  simp only [rules, hard, soft, and_true, durations_iff, cantus_iff, rhythm_iff, endpoints_iff,
    parallels_iff, violations_iff, Passage]

theorem extends_third {cf cp : Voice} (h : ValidCounterpoint (speciesRules .third) cf cp) :
    ValidCounterpoint rules cf cp := by
  obtain ⟨hd, hc, hr, he, hp, hl⟩ := (valid_iff .third cf cp).mp h
  exact (passage_iff cf cp).mpr ⟨hd, hc, hr, he, hp, fun l s r hx ↦ Or.inl (hl l s r hx)⟩

namespace Example

def cantus : Voice := ⟨[.note ⟨.C, 0, 4⟩ 4, .note ⟨.B, 0, 3⟩ 4]⟩

def opening : List Event := [.note ⟨.C, 0, 5⟩ 1, .note ⟨.B, 0, 4⟩ 1,
  .note ⟨.G, 0, 4⟩ 1, .note ⟨.A, 0, 4⟩ 1]

def line : Voice := ⟨opening ++ [.note ⟨.B, 0, 4⟩ 4]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem strict_extension : ValidCounterpoint rules cantus line ∧
    ¬ ValidCounterpoint (speciesRules .third) cantus line ∧
    dissonances .third (CounterpointInput.ofVoices cantus line) = [⟨1, some 0, some 1⟩] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

def longer : Voice := ⟨cantus.events ++ [.note ⟨.A, 0, 3⟩ 4]⟩

def broken : Voice := ⟨opening ++ [.note ⟨.B, 0, 4⟩ 1, .note ⟨.F, 0, 4⟩ 1,
  .note ⟨.D, 0, 5⟩ 1, .note ⟨.D, 0, 5⟩ 1, .note ⟨.A, 0, 4⟩ 4]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem later_fault : ¬ ValidCounterpoint rules longer broken ∧
    violations (CounterpointInput.ofVoices longer broken) = [⟨5, some 1, some 5⟩] := by
  constructor <;> decide +kernel

end Example

end Musiclib.Syntax.Counterpoint.Species.Cambiata
