import Core.Pitch

/-!
# Headed music trees and a grammar of tonal functions

An ordered binary tree records the choice of a head for each pair of adjacent spans.
This implements the single-event, ordinary-reduction case of Lerdahl & Jackendoff,
*A Generative Theory of Tonal Music* (1983), TSRWFR 1, 2 and 3a, pp. 158–159.
Grouping, meter and the preference rules that guide a listener's choices are external inputs.

`Functional.Derives` checks the regional expansions (4)–(10) in Martin Rohrmeier,
[Towards a generative syntax of tonal harmony](https://doi.org/10.1080/17459737.2011.573676),
§3.2.1 (2011). The terminal vocabulary selects I, IV and V from rules (20), (22) and (23)
in §3.3.2, in a single major key. Head annotations combine these rules with ordinary
head inheritance: a preparation attaches to its goal, an outgoing dominant attaches to
the preceding tonic region, and either child may head a same-function prolongation.
-/

namespace Musiclib.Syntax

open Musiclib.Core

inductive HeadSide where
  | left | right
  deriving DecidableEq, Repr

/-- The leaves are events in temporal order. A join records the head child of its span. -/
inductive MusicTree (α : Type*) where
  | event (value : α)
  | join (side : HeadSide) (left right : MusicTree α)
  deriving DecidableEq, Repr

namespace MusicTree

variable {α : Type*}

def surface : MusicTree α → List α
  | .event e => [e]
  | .join _ l r => l.surface ++ r.surface

def head : MusicTree α → α
  | .event e => e
  | .join .left l _ => l.head
  | .join .right _ r => r.head

/-- Ordinary reduction always chooses an event actually present in the span. -/
theorem head_mem_surface (t : MusicTree α) : t.head ∈ t.surface := by
  induction t with
  | event => simp [head, surface]
  | join side l r hl hr => cases side <;> simp [head, surface, hl, hr]

end MusicTree

namespace Functional

/-- Rohrmeier's TR, SR (predominant/subdominant) and DR, respectively. -/
inductive Region where
  | tonic | predominant | dominant
  deriving DecidableEq, Repr

/-- The selected terminal for each region, measured from the major-key tonic. -/
def Region.rootOffset : Region → Interval
  | .tonic => ⟨0, 0⟩
  | .predominant => ⟨3, 5⟩
  | .dominant => ⟨4, 7⟩

/-- The three actual pitches of a triad, in bass-to-soprano order. -/
structure Triad where
  bass : SpelledPitch
  middle : SpelledPitch
  soprano : SpelledPitch
  deriving DecidableEq, Repr

/-- The inherited key determines the root spelling modulo octaves. The terminal is a
close, root-position major triad: both the diatonic and chromatic intervals must fit. -/
def Realizes (key : SpelledPitch) (region : Region) (c : Triad) : Prop :=
  (Interval.between key c.bass).diatonic % 7 = region.rootOffset.diatonic ∧
  c.bass.pitchClass = key.pitchClass + (region.rootOffset.chromatic : PitchClass12) ∧
  Interval.between c.bass c.middle = ⟨2, 4⟩ ∧ Interval.between c.bass c.soprano = ⟨4, 7⟩

instance (key : SpelledPitch) (region : Region) (c : Triad) : Decidable (Realizes key region c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- A grammatical analysis of an annotated surface. Rules 4 and 5 require a terminal
chord at the right; rule 6 takes a full dominant region there. The key is inherited
unchanged down the entire derivation. -/
inductive Derives (key : SpelledPitch) : Region → MusicTree Triad → Prop where
  /-- Rules 8–10 followed by terminal realization. -/
  | terminal {f : Region} {c : Triad} : Realizes key f c → Derives key f (.event c)
  /-- Rule 4: TR → DR t. -/
  | resolve {d : MusicTree Triad} {t : Triad} : Derives key .dominant d →
      Realizes key .tonic t → Derives key .tonic (.join .right d (.event t))
  /-- Rule 5: DR → SR d. -/
  | prepare {s : MusicTree Triad} {d : Triad} : Derives key .predominant s →
      Realizes key .dominant d → Derives key .dominant (.join .right s (.event d))
  /-- Rule 6: TR → TR DR. -/
  | depart {t d : MusicTree Triad} : Derives key .tonic t → Derives key .dominant d →
      Derives key .tonic (.join .left t d)
  /-- Rule 7: XR → XR XR. -/
  | prolong {f : Region} (side : HeadSide) {l r : MusicTree Triad} :
      Derives key f l → Derives key f r → Derives key f (.join side l r)

/-- The inherited key and the claimed regional function agree with the selected head. -/
theorem Derives.head_realizes {key : SpelledPitch} {f : Region} {t : MusicTree Triad}
    (h : Derives key f t) : Realizes key f t.head := by
  induction h with
  | terminal hc => exact hc
  | resolve _ ht _ => exact ht
  | prepare _ hd _ => exact hd
  | depart _ _ ht _ => exact ht
  | prolong side _ _ hl hr => cases side <;> assumption

namespace Examples

def cMajor : SpelledPitch := ⟨.C, 0, 4⟩
def chordI : Triad := ⟨cMajor, ⟨.E, 0, 4⟩, ⟨.G, 0, 4⟩⟩
def chordIV : Triad := ⟨⟨.F, 0, 4⟩, ⟨.A, 0, 4⟩, ⟨.C, 0, 5⟩⟩
def chordV : Triad := ⟨⟨.G, 0, 4⟩, ⟨.B, 0, 4⟩, ⟨.D, 0, 5⟩⟩

/-- IV prepares V, which in turn prepares I. -/
theorem authenticCadence : Derives cMajor .tonic
    (.join .right (.join .right (.event chordIV) (.event chordV)) (.event chordI)) :=
  .resolve (.prepare (.terminal (by decide)) (by decide)) (by decide)

/-- IV–I has a tonic head, but the selected grammar has no direct plagal production. -/
theorem excludesDirectPlagal : ¬ Derives cMajor .tonic
    (.join .right (.event chordIV) (.event chordI)) := by
  intro h
  cases h with
  | resolve hd _ => exact (by decide : ¬ Realizes cMajor .dominant chordIV) hd.head_realizes
  | prolong _ hl _ => exact (by decide : ¬ Realizes cMajor .tonic chordIV) hl.head_realizes

/-- G–B♭–D has the right root in C major, but fails the chord-quality attribute. -/
theorem rejectsMinorDominant : ¬ Derives cMajor .dominant
    (.event ⟨⟨.G, 0, 4⟩, ⟨.B, -1, 4⟩, ⟨.D, 0, 5⟩⟩) := by
  intro h
  have invalid : ¬ Realizes cMajor .dominant ⟨⟨.G, 0, 4⟩, ⟨.B, -1, 4⟩, ⟨.D, 0, 5⟩⟩ := by decide
  exact invalid h.head_realizes

end Examples
end Functional
end Musiclib.Syntax
