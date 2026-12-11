import Syntax.Functional

/-!
# Melodic prolongation and reduction

This elementary Schenkerian fragment models a single written line. Its elaborations
are repetition, a complete upper or lower neighbor, passing tones and triadic arpeggiation.
A step here is a spelled diatonic second of one or two semitones. `Syntax.TonalReduction`
uses these reductions for both the Urlinie and the bass arpeggiation of a two-voice score. The input includes the proposed grouping and the retained structural head.

`Step a b` certifies one reduction from foreground `a` to the less elaborated `b`.
The same proof read in reverse certifies the corresponding elaboration. Context rules
allow a local reduction at either child of an arbitrarily deep tree.
-/

namespace Musiclib.Syntax.Schenker

open Musiclib.Core

abbrev Melody := MusicTree SpelledPitch

/-- An ascending spelled second, spanning one or two semitones. -/
def UpStep (p q : SpelledPitch) : Prop :=
  (Interval.between p q).diatonic = 1 ∧
    ((Interval.between p q).chromatic = 1 ∨ (Interval.between p q).chromatic = 2)

instance (p q : SpelledPitch) : Decidable (UpStep p q) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

/-- A complete neighbor departs by a second, then returns to the same written pitch. -/
def Neighbor (p ornament : SpelledPitch) : Prop := UpStep p ornament ∨ UpStep ornament p

/-- The passing note connects two structural endpoints by seconds in the same direction. -/
def Passing (p ornament r : SpelledPitch) : Prop :=
  (UpStep p ornament ∧ UpStep ornament r) ∨ (UpStep r ornament ∧ UpStep ornament p)

instance (p q : SpelledPitch) : Decidable (Neighbor p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (p q r : SpelledPitch) : Decidable (Passing p q r) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- A three-event span. The middle event attaches to the arrival, leaving the choice
of structural head between the departure and the arrival. -/
def figure (side : HeadSide) (p q r : SpelledPitch) : Melody :=
  .join side (.event p) (.join .right (.event q) (.event r))

/-- A spelled major or minor triad in root position, spread as a melodic figure. -/
def Arpeggiation (p q r : SpelledPitch) : Prop :=
  (Interval.between p q = ⟨2, 3⟩ ∨ Interval.between p q = ⟨2, 4⟩) ∧ Interval.between p r = ⟨4, 7⟩

instance (p q r : SpelledPitch) : Decidable (Arpeggiation p q r) := inferInstanceAs (Decidable (_ ∧ _))

/-- Local contractions and their closure under an ordered tree context. -/
inductive Step : Melody → Melody → Prop where
  | repetition (side : HeadSide) (p : SpelledPitch) :
      Step (.join side (.event p) (.event p)) (.event p)
  | neighbor (side : HeadSide) {p q : SpelledPitch} : Neighbor p q →
      Step (figure side p q p) (.event p)
  | passing (side : HeadSide) {p q r : SpelledPitch} : Passing p q r →
      Step (figure side p q r) (.join side (.event p) (.event r))
  | arpeggiation (side : HeadSide) {p q r : SpelledPitch} : Arpeggiation p q r →
      Step (figure side p q r) (.join side (.event p) (.event r))
  | left (side : HeadSide) {a a' : Melody} (b : Melody) : Step a a' →
      Step (.join side a b) (.join side a' b)
  | right (side : HeadSide) (a : Melody) {b b' : Melody} : Step b b' →
      Step (.join side a b) (.join side a b')

/-- A contextual reduction preserves the selected structural pitch, including register. -/
theorem Step.head_eq {a b : Melody} (h : Step a b) : a.head = b.head := by
  induction h with
  | repetition side _ => cases side <;> rfl
  | neighbor side _ => cases side <;> rfl
  | passing side _ | arpeggiation side _ => cases side <;> rfl
  | left side _ _ ih => cases side <;> simp [MusicTree.head, ih]
  | right side _ _ ih => cases side <;> simp [MusicTree.head, ih]

/-- Foreground reduction strictly decreases the number of sounding events. -/
theorem Step.shortens {a b : Melody} (h : Step a b) : b.surface.length < a.surface.length := by
  induction h with
  | repetition | neighbor | passing | arpeggiation => simp [figure, MusicTree.surface]
  | left _ _ _ ih => simpa [MusicTree.surface] using ih
  | right _ _ _ ih => simpa [MusicTree.surface] using ih

/-- Every retained pitch is an original event and the retained events keep their order. -/
theorem Step.surface_sublist {a b : Melody} (h : Step a b) : b.surface.Sublist a.surface := by
  induction h with
  | repetition => exact .cons _ (.refl _)
  | neighbor => exact .cons_cons _ (List.nil_sublist _)
  | passing | arpeggiation => exact .cons_cons _ (.cons _ (.refl _))
  | left _ _ _ ih => exact ih.append_right _
  | right _ _ _ ih => exact ih.append_left _

/-- A checked sequence of foreground-to-background reductions. -/
inductive Reduces : Melody → Melody → Prop where
  | refl (t : Melody) : Reduces t t
  | cons {a b c : Melody} : Step a b → Reduces b c → Reduces a c

theorem Reduces.head_eq {a b : Melody} (h : Reduces a b) : a.head = b.head := by
  induction h with
  | refl => rfl
  | cons step _ ih => exact step.head_eq.trans ih

theorem Reduces.surface_sublist {a b : Melody} (h : Reduces a b) : b.surface.Sublist a.surface := by
  induction h with
  | refl => exact .refl _
  | cons step _ ih => exact ih.trans step.surface_sublist

namespace Examples

private def c : SpelledPitch := ⟨.C, 0, 4⟩
private def d : SpelledPitch := ⟨.D, 0, 4⟩
private def e : SpelledPitch := ⟨.E, 0, 4⟩
private def g : SpelledPitch := ⟨.G, 0, 4⟩

/-- C–D–C is a complete upper neighbor. A second C after that group is a repetition. -/
theorem nestedNeighbor : Reduces (.join .left (figure .right c d c) (.event c)) (.event c) :=
  .cons (.left .left _ (.neighbor .right (by decide))) (.cons (.repetition .left c) (.refl _))

/-- E–D–C reduces to E–C, with the arrival C retained as head. -/
theorem descendingPassing : Step (figure .right e d c) (.join .right (.event e) (.event c)) :=
  .passing .right (by decide)

/-- C–G–C leaps a fifth, so it cannot contract to C as a complete neighbor. -/
theorem rejectsLeapNeighbor : ¬ Step (figure .left c g c) (.event c) := by
  intro h
  cases h with
  | neighbor _ hstep => exact (by decide : ¬ Neighbor c g) hstep

end Examples
end Musiclib.Syntax.Schenker
