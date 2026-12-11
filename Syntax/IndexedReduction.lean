import Syntax.Schenker
import Syntax.RuleSet

/-! # Foreground-to-background reduction retaining original note identities -/

namespace Musiclib.Syntax.Schenker
open Musiclib.Core

structure NoteRef where
  index : Nat
  pitch : SpelledPitch
  deriving DecidableEq

/-- Timelines number rests as well as notes. Filtering after numbering preserves score indices. -/
def references (v : Voice) : List NoteRef := (timeline v).filterMap fun e =>
  e.pitch.map fun p => ⟨e.index,p⟩

abbrev IndexedMelody := MusicTree NoteRef

def erase : IndexedMelody → Melody
  | .event e => .event e.pitch
  | .join side l r => .join side (erase l) (erase r)

@[simp] theorem erase_surface (t : IndexedMelody) : (erase t).surface = t.surface.map NoteRef.pitch := by
  induction t <;> simp_all [erase,MusicTree.surface]

def span (s : HeadSide) (p q r : NoteRef) : IndexedMelody :=
  .join s (.event p) (.join .right (.event q) (.event r))

def keep : HeadSide → NoteRef → NoteRef → NoteRef
  | .left, l, _ => l | .right, _, r => r

inductive IndexedStep : IndexedMelody → IndexedMelody → Prop where
  | repetition (s : HeadSide) {a b : NoteRef} (same : a.pitch = b.pitch) :
      IndexedStep (.join s (.event a) (.event b)) (.event (keep s a b))
  | neighbor (s : HeadSide) {a b c : NoteRef} (same : a.pitch = c.pitch) (step : Neighbor a.pitch b.pitch) :
      IndexedStep (span s a b c) (.event (keep s a c))
  | passing (s : HeadSide) {a b c : NoteRef} (h : Passing a.pitch b.pitch c.pitch) :
      IndexedStep (span s a b c) (.join s (.event a) (.event c))
  | arpeggiation (s : HeadSide) {a b c : NoteRef} (h : Arpeggiation a.pitch b.pitch c.pitch) :
      IndexedStep (span s a b c) (.join s (.event a) (.event c))
  | left (s : HeadSide) (b : IndexedMelody) {a a'} : IndexedStep a a' → IndexedStep (.join s a b) (.join s a' b)
  | right (s : HeadSide) (a : IndexedMelody) {b b'} : IndexedStep b b' → IndexedStep (.join s a b) (.join s a b')

theorem IndexedStep.erase_step {a b} (h : IndexedStep a b) : Step (erase a) (erase b) := by
  induction h with
  | repetition s same => cases s <;> simp only [erase,keep,same] <;> exact .repetition _ _
  | neighbor s same step => cases s <;> simp only [erase,span,keep,← same] <;> exact .neighbor _ step
  | passing s h => exact .passing s h
  | arpeggiation s h => exact .arpeggiation s h
  | left s b _ ih => exact .left s (erase b) ih
  | right s a _ ih => exact .right s (erase a) ih

theorem IndexedStep.sublist {a b} (h : IndexedStep a b) : b.surface.Sublist a.surface := by
  induction h with
  | repetition s _ => cases s
                      · exact .cons_cons _ (List.nil_sublist _)
                      · exact .cons _ (.refl _)
  | neighbor s _ _ => cases s
                      · exact .cons_cons _ (List.nil_sublist _)
                      · exact .cons _ (.cons _ (.refl _))
  | passing | arpeggiation => exact .cons_cons _ (.cons _ (.refl _))
  | left s b _ ih => exact ih.append_right _
  | right s a _ ih => exact ih.append_left _

inductive IndexedReduces : IndexedMelody → IndexedMelody → Prop where
  | refl (a) : IndexedReduces a a
  | cons {a b c} : IndexedStep a b → IndexedReduces b c → IndexedReduces a c

theorem IndexedReduces.erase_steps {a b} (h : IndexedReduces a b) : Reduces (erase a) (erase b) := by
  induction h with
  | refl => exact .refl _
  | cons h _ ih => exact .cons h.erase_step ih

/-- Both index projections come from the two actual events on the same positive-length slice. -/
def alignedIndices (b u : Voice) : List (Nat × Nat) :=
  (CounterpointInput.ofVoices b u).slices.map fun s => (s.cf.index,s.cp.index)

structure VoiceReduction (v : Voice) (background : Melody) where
  foreground : IndexedMelody
  retained : IndexedMelody
  source : foreground.surface = references v
  steps : IndexedReduces foreground retained
  target : erase retained = background

def VoiceReduction.indices {v : Voice} {m : Melody} (h : VoiceReduction v m) := h.retained.surface.map NoteRef.index

theorem VoiceReduction.sublist {v m} (h : VoiceReduction v m) : h.retained.surface.Sublist (references v) := by
  rw [← h.source]
  have aux {a b} (s : IndexedReduces a b) : b.surface.Sublist a.surface := by
    induction s with
    | refl => exact .refl _
    | cons st _ ih => exact ih.trans st.sublist
  exact aux h.steps

theorem VoiceReduction.indices_of_equal_length {v m} (h : VoiceReduction v m)
    (e : m.surface.length = (references v).length) : h.indices = (references v).map NoteRef.index := by
  apply congrArg (List.map NoteRef.index)
  apply h.sublist.eq_of_length
  simpa [← h.target] using e

end Musiclib.Syntax.Schenker
