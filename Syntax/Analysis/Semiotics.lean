import Math.Observation
import Syntax.Schenker
import Core.Time
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Analysis.Semiotics
open Musiclib.Core Musiclib.Syntax.Functional Musiclib.Syntax.Schenker

inductive Topic where
  | fanfare | march
  deriving DecidableEq

inductive Sense where
  | announcement | procession | ceremony
  deriving DecidableEq

inductive Plan where
  | signal (base : SpelledPitch) (unit : Duration)
  | parade (chord : Triad) (unit : Duration)

def Plan.intention : Plan → Sense
  | .signal _ _ => .announcement
  | .parade _ _ => .procession

def Plan.trace : Plan → Voice
  | .signal p d => ⟨[.note p d, .note (Interval.applyTo ⟨2, 4⟩ p) d,
      .note (Interval.applyTo ⟨4, 7⟩ p) (d + d)]⟩
  | .parade chord d => ⟨[.note chord.bass d, .note chord.middle d,
      .note chord.soprano (d + d)]⟩

def Plan.admissible : Plan → Prop
  | .signal _ d => 0 < d
  | .parade c d => 0 < d ∧ Realizes c.bass .tonic c

abbrev Produced (p : Plan) (v : Voice) := p.admissible ∧ p.trace = v

def cues (v : Voice) : List Topic :=
  match v.events with
  | [.note a x, .note b y, .note c z] =>
    if 0 < x ∧ 0 < y ∧ 0 < z then
      (if Arpeggiation a b c then [Topic.fanfare] else []) ++
      (if x = y ∧ z = x + x then [Topic.march] else [])
    else []
  | _ => []

abbrev Convention := List (Topic × Sense)

abbrev Interprets (code : Convention) (v : Voice) (m : Sense) : Prop :=
  ∃ t ∈ cues v, (t, m) ∈ code

abbrev Reception (p : Plan) (code : Convention) (v : Voice) (m : Sense) : Prop :=
  Produced p v ∧ Interprets code v m

theorem extend_convention {c d : Convention} (h : ∀ pair ∈ c, pair ∈ d)
    {v : Voice} {m : Sense} (hm : Interprets c v m) : Interprets d v m := by
  obtain ⟨t, ht, link⟩ := hm
  exact ⟨t, ht, h _ link⟩

theorem no_cue {v : Voice} (h : cues v = []) (c : Convention) (m : Sense) :
    ¬ Interprets c v m := by
  rintro ⟨t, ht, _⟩
  rw [h] at ht
  cases ht

theorem common_trace {p q : Plan} {v : Voice} (hp : Produced p v) (hq : Produced q v)
    (code : Convention) (m : Sense) : Reception p code v m ↔ Reception q code v m :=
  ⟨fun h ↦ ⟨hq, h.2⟩, fun h ↦ ⟨hp, h.2⟩⟩

theorem obstructs_decoding {p q : Plan} {v : Voice} (hp : Produced p v) (hq : Produced q v)
    (hne : p.intention ≠ q.intention) :
    ¬ ∃ read : Voice → Sense, ∀ r : Plan, r.admissible → read r.trace = r.intention := by
  rintro ⟨read, valid⟩
  have a := valid p hp.1
  have b := valid q hq.1
  rw [hp.2] at a
  rw [hq.2] at b
  exact hne (a.symm.trans b)

theorem signal_arpeggiates (p : SpelledPitch) :
    Arpeggiation p (Interval.applyTo ⟨2, 4⟩ p) (Interval.applyTo ⟨4, 7⟩ p) := by
  exact ⟨Or.inr (Interval.between_applyTo _ _), Interval.between_applyTo _ _⟩

theorem signal_cues (p : SpelledPitch) {d : Duration} (hd : 0 < d) :
    cues (Plan.signal p d).trace = [.fanfare, .march] := by
  simp [cues, Plan.trace, hd, add_pos hd hd, signal_arpeggiates]

inductive Position where
  | beginning | middle | ending | whole
  deriving DecidableEq

def position : List Event → List Event → Position
  | [], [] => .whole
  | [], _ :: _ => .beginning
  | _ :: _, [] => .ending
  | _ :: _, _ :: _ => .middle

abbrev Occurs (piece segment : Voice) (pos : Position) : Prop :=
  segment.events ≠ [] ∧ ∃ left right : List Event,
    piece.events = left ++ segment.events ++ right ∧ position left right = pos

theorem framing (v : Voice) (hv : v.events ≠ []) (inner : List Event) :
    let piece : Voice := ⟨v.events ++ inner ++ v.events⟩
    Occurs piece v .beginning ∧ Occurs piece v .ending := by
  cases v with
  | mk events =>
    cases events with
    | nil => exact (hv rfl).elim
    | cons a rest =>
      constructor
      · refine ⟨hv, [], inner ++ (a :: rest), by simp [List.append_assoc], ?_⟩
        cases inner <;> rfl
      · exact ⟨hv, (a :: rest) ++ inner, [], by simp, rfl⟩

namespace Example

open Musiclib.Syntax.Functional.Examples

def announcement := Plan.signal cMajor 1
def procession := Plan.parade chordI 1
def call : Voice := ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.E, 0, 4⟩ 1, .note ⟨.G, 0, 4⟩ 2]⟩

def trumpet : Convention := [(.fanfare, .announcement)]
def parade : Convention := [(.march, .procession)]
def court : Convention := [(.fanfare, .ceremony), (.march, .procession)]

theorem signal_origin : Produced announcement call :=
  ⟨(by decide : (0 : Duration) < 1), by decide +kernel⟩

theorem march_origin : Produced procession call := by
  refine ⟨?_, by decide +kernel⟩
  change (0 : Duration) < 1 ∧ Realizes cMajor .tonic chordI
  decide

theorem no_inverse :
    ¬ ∃ read : Voice → Sense, ∀ p : Plan, p.admissible → read p.trace = p.intention :=
  obstructs_decoding signal_origin march_origin (by decide)

theorem interpretations : Reception announcement trumpet call .announcement ∧
    Reception announcement parade call .procession ∧ Interprets court call .ceremony ∧
    Interprets court call .procession ∧ ¬ Interprets court call .announcement := by
  have hc : cues call = [.fanfare, .march] := by
    rw [← signal_origin.2]
    exact signal_cues cMajor (by decide : (0 : Duration) < 1)
  refine ⟨⟨signal_origin, ?_⟩, ⟨signal_origin, ?_⟩, ?_, ?_, ?_⟩ <;>
    unfold Interprets <;> rw [hc] <;> decide

def steps : Voice := ⟨[.note ⟨.C, 0, 4⟩ 1, .note ⟨.D, 0, 4⟩ 1, .note ⟨.E, 0, 4⟩ 2]⟩

theorem removes_triad : Interprets parade steps .procession ∧
    ¬ Interprets trumpet steps .announcement := by decide +kernel

theorem return_of_call : Occurs ⟨call.events ++ steps.events ++ call.events⟩ call .beginning ∧
    Occurs ⟨call.events ++ steps.events ++ call.events⟩ call .ending :=
  framing call (by decide) steps.events

end Example
open Musiclib.Math.Observation

abbrev Origin := {p : Plan // p.admissible}

def traceOf (p : Origin) := p.val.trace

def intended (p : Origin) := p.val.intention

theorem decoder_iff : (∃! read, Factors traceOf intended read) ↔
    ∀ p q : Plan, p.admissible → q.admissible → p.trace = q.trace → p.intention = q.intention := by
  rw [unique_factor_iff]
  exact ⟨fun h p q hp hq ↦ h ⟨p, hp⟩ ⟨q, hq⟩,
    fun h p q ↦ h p.val q.val p.property q.property⟩

theorem context_iff {W : Type*} (c : Origin → W) :
    (∃! read, Factors (fun p ↦ (traceOf p, c p)) intended read) ↔
    ∀ p q, traceOf p = traceOf q → c p = c q → intended p = intended q := by
  simp only [unique_factor_iff, Prod.mk.injEq, and_imp]

def isSignal (p : Origin) : Bool := match p.val with
  | .signal .. => true
  | .parade .. => false

theorem context_resolves :
    (¬ ∃! read, Factors traceOf intended read) ∧
    ∃! read, Factors (fun p ↦ (traceOf p, isSignal p)) intended read := by
  rw [decoder_iff, context_iff]
  constructor
  · intro h
    exact absurd (h _ _ Example.signal_origin.1 Example.march_origin.1
      (Example.signal_origin.2.trans Example.march_origin.2.symm)) (by decide)
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ _ hc
    cases p <;> cases q <;> simp_all only [isSignal, intended, Plan.intention,
      Bool.false_eq_true, Bool.true_eq_false]

def readings (c : Convention) (v : Voice) : Set Sense := {m | Interprets c v m}

theorem intention_allowed (c : Convention) :
    (∀ p : Origin, Interprets c (traceOf p) (intended p)) ↔
    ∀ v, possible traceOf intended v ⊆ readings c v :=
  allows_iff traceOf intended (readings c)

theorem reception_exact (c : Convention) :
    (∀ p : Origin, (readings c (traceOf p)).Nonempty ∧ readings c (traceOf p) ⊆ {intended p}) ↔
    ∃! f, Factors traceOf intended f ∧ ∀ v : Set.range traceOf, readings c v.val = {f v} :=
  reception_iff traceOf intended (readings c)

theorem empty_convention :
    (∀ p : Origin, readings [] (traceOf p) ⊆ {intended p}) ∧
    ¬ ∃! f, Factors traceOf intended f := by
  refine ⟨?_, context_resolves.1⟩
  intro p m h
  obtain ⟨t, _, ht⟩ := h
  cases ht

namespace Example

theorem strict_refinement :
    possible (fun p ↦ (traceOf p, isSignal p)) intended (call, true) ⊂
      possible traceOf intended call := by
  refine ⟨possible_refinement _ _ _ _ _, ?_⟩
  intro sub
  have hm : Sense.procession ∈ possible traceOf intended call :=
    ⟨⟨procession, march_origin.1⟩, march_origin.2, rfl⟩
  obtain ⟨⟨p, hp⟩, eq, hs⟩ := sub hm
  have hc := congrArg Prod.snd eq
  cases p with
  | signal => cases hs
  | parade => cases hc

theorem receiver_disagrees :
    ¬ possible traceOf intended call ⊆ readings court call ∧
    ¬ readings court call ⊆ possible traceOf intended call := by
  constructor
  · intro h
    exact interpretations.2.2.2.2 (h ⟨⟨announcement, signal_origin.1⟩, signal_origin.2, rfl⟩)
  · intro h
    obtain ⟨⟨p, _⟩, _, he⟩ := h interpretations.2.2.1
    cases p <;> cases he

end Example
end Musiclib.Syntax.Analysis.Semiotics
