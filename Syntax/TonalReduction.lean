import Syntax.IndexedReduction

/-! # Spelled tonal functions and two-voice reductions to a fundamental structure -/

namespace Musiclib.Syntax
open Musiclib.Core

inductive Mode where | major | minor
  deriving DecidableEq, Repr

/-- The written tonic includes its letter, alteration and register. -/
structure Key where
  tonic : SpelledPitch
  mode : Mode
  deriving DecidableEq, Repr

namespace Functional

/-- Harmonic minor has minor i and iv, with a raised leading tone in V. -/
def chordThird (mode : Mode) (region : Region) : ℤ :=
  match mode, region with | .minor, .tonic | .minor, .predominant => 3 | _, _ => 4

def KeyRealizes (key : Key) (role : Region) (c : Triad) : Prop :=
  (Interval.between key.tonic c.bass).diatonic % 7 = role.rootOffset.diatonic ∧
  c.bass.pitchClass = key.tonic.pitchClass + (role.rootOffset.chromatic : PitchClass12) ∧
  Interval.between c.bass c.middle = ⟨2, chordThird key.mode role⟩ ∧
  Interval.between c.bass c.soprano = ⟨4,7⟩

instance (k : Key) (f : Region) (c : Triad) : Decidable (KeyRealizes k f c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

@[simp] theorem realizesMajor (p : SpelledPitch) (f : Region) (c : Triad) :
    KeyRealizes ⟨p, .major⟩ f c ↔ Realizes p f c := Iff.rfl

/-- A function-labelled derivation with the inherited key fixed at each production. -/
inductive FunctionTree (key : Key) : Region → Type where
  | chord {f : Region} (c : Triad) (realizes : KeyRealizes key f c) : FunctionTree key f
  | resolve (d : FunctionTree key .dominant) (c : Triad) (hc : KeyRealizes key .tonic c) : FunctionTree key .tonic
  | prepare (s : FunctionTree key .predominant) (c : Triad) (hc : KeyRealizes key .dominant c) : FunctionTree key .dominant
  | depart (t : FunctionTree key .tonic) (d : FunctionTree key .dominant) : FunctionTree key .tonic
  | prolong {f : Region} (side : HeadSide) (l r : FunctionTree key f) : FunctionTree key f

variable {k : Key} {f : Region}

def FunctionTree.forget : {g : Region} → FunctionTree k g → MusicTree Triad
  | _, .chord c _ => .event c
  | _, .resolve d c _ => .join .right d.forget (.event c)
  | _, .prepare s c _ => .join .right s.forget (.event c)
  | _, .depart t d => .join .left t.forget d.forget
  | _, .prolong side l r => .join side l.forget r.forget

theorem FunctionTree.head_valid (t : FunctionTree k f) : KeyRealizes k f t.forget.head := by
  induction t with
  | chord c hc | resolve _ c hc _ | prepare _ c hc _ => exact hc
  | depart _ _ ih _ => exact ih
  | prolong side _ _ hl hr => cases side <;> assumption

/-- The leading tone of an E-flat minor dominant is D natural. -/
example : KeyRealizes ⟨⟨.E,-1,3⟩,.minor⟩ .dominant ⟨⟨.B,-1,3⟩,⟨.D,0,4⟩,⟨.F,0,4⟩⟩ := by decide

end Functional

namespace Schenker

/-- Structural outer voices of a three-line (3–2–1) Ursatz. -/
structure Ursatz (k : Key) where
  upper : Melody
  bass : Melody
  urlinie : upper.surface = [Interval.applyTo ⟨9, 12 + Functional.chordThird k.mode .tonic⟩ k.tonic,
    Interval.applyTo ⟨8,14⟩ k.tonic, Interval.applyTo ⟨7,12⟩ k.tonic]
  bassbrechung : bass.surface = [k.tonic, Interval.applyTo ⟨4,7⟩ k.tonic, k.tonic] ∨
    bass.surface = [k.tonic, Interval.applyTo ⟨-3,-5⟩ k.tonic, k.tonic]

/-- Sounded pitches preserve the score's ordering and original spellings. -/
def sounding (v : Voice) : List SpelledPitch := (references v).map NoteRef.pitch

/-- Every proposed structural sonority must occur simultaneously in the original two voices. -/
def sonorities (b u : Voice) : List (SpelledPitch × SpelledPitch) :=
  ((CounterpointInput.ofVoices b u).slices).filterMap fun s => do return (← s.cf.pitch, ← s.cp.pitch)

/-- Verify both foreground parses against the input score and contract them to an anchored Ursatz. -/
structure ScoreReduction (s : Score) {k : Key} (result : Ursatz k) where
  bassVoice : Voice
  upperVoice : Voice
  source : s.voices = [bassVoice, upperVoice]
  bass : VoiceReduction bassVoice result.bass
  upper : VoiceReduction upperVoice result.upper
  simultaneous : (bass.indices.zip upper.indices).Sublist (alignedIndices bassVoice upperVoice)

theorem ScoreReduction.retains {s : Score} {k : Key} {u : Ursatz k} (h : ScoreReduction s u) :
    u.upper.surface.Sublist (sounding h.upperVoice) ∧ u.bass.surface.Sublist (sounding h.bassVoice) :=
  by constructor
     · simpa [sounding,← h.upper.target] using h.upper.sublist.map NoteRef.pitch
     · simpa [sounding,← h.bass.target] using h.bass.sublist.map NoteRef.pitch

namespace ScoreExample

private def c : SpelledPitch := ⟨.C,0,3⟩
private def f : SpelledPitch := ⟨.F,0,3⟩
private def e : SpelledPitch := ⟨.E,0,3⟩
private def g : SpelledPitch := ⟨.G,0,3⟩
private def c4 : SpelledPitch := ⟨.C,0,4⟩
private def d4 : SpelledPitch := ⟨.D,0,4⟩
private def e4 : SpelledPitch := ⟨.E,0,4⟩
private def f4 : SpelledPitch := ⟨.F,0,4⟩

private def voice (ps : List SpelledPitch) : Voice := ⟨ps.map fun p => .note p 1⟩
private def b := voice [c,e,f,g,c]
private def u := voice [e4,f4,e4,d4,c4]

def score : Score := ⟨[b,u]⟩

def background : Ursatz ⟨c,.major⟩ :=
  ⟨.join .right (.event e4) (.join .right (.event d4) (.event c4)),
   .join .right (.join .left (.event c) (.event g)) (.event c), rfl, Or.inl rfl⟩

/-- The bass passing tone fills E–G in a C-major arpeggiation. The soprano has an upper neighbor.
The structural sonorities survive on beats 0, 3 and 4. -/
def analysis : ScoreReduction score background where
  bassVoice := b
  upperVoice := u
  source := rfl
  bass := {
    foreground := .join .right (.join .left (.event ⟨0,c⟩) (span .right ⟨1,e⟩ ⟨2,f⟩ ⟨3,g⟩)) (.event ⟨4,c⟩)
    retained := .join .right (.join .left (.event ⟨0,c⟩) (.event ⟨3,g⟩)) (.event ⟨4,c⟩)
    source := rfl
    steps := .cons (.left .right _ (.right .left _ (.passing .right (by decide))))
      (.cons (.left .right _ (.arpeggiation .left (by decide))) (.refl _))
    target := rfl }
  upper := {
    foreground := .join .right (span .left ⟨0,e4⟩ ⟨1,f4⟩ ⟨2,e4⟩) (.join .right (.event ⟨3,d4⟩) (.event ⟨4,c4⟩))
    retained := .join .right (.event ⟨0,e4⟩) (.join .right (.event ⟨3,d4⟩) (.event ⟨4,c4⟩))
    source := rfl
    steps := .cons (.left .right _ (.neighbor .left rfl (by decide))) (.refl _)
    target := rfl }
  simultaneous := by decide +kernel

private def g2 : SpelledPitch := ⟨.G,0,2⟩
private def held : Voice := ⟨[.note c 3,.note g2 1,.note c 1]⟩
private def early : Voice := ⟨[.note e4 1,.note d4 1,.note c4 2]⟩
private def late : Voice := ⟨[.note c 2,.note g2 1,.note c 1]⟩

def lowerBackground : Ursatz ⟨c,.major⟩ :=
  ⟨background.upper,.join .right (.join .left (.event c) (.event g2)) (.event c),rfl,Or.inr rfl⟩

private def lowerBassReduction (v : Voice) (h : references v = [⟨0,c⟩, ⟨1,g2⟩, ⟨2,c⟩]) :
    VoiceReduction v lowerBackground.bass where
  foreground := .join .right (.join .left (.event ⟨0,c⟩) (.event ⟨1,g2⟩)) (.event ⟨2,c⟩)
  retained := _
  source := h.symm
  steps := .refl _
  target := rfl

/-- The original C3 lasts until beat three and overlaps either written E4. This parse
retains the second E4, and the following D4 and G2 start together. -/
def heldAnalysis : ScoreReduction ⟨[held,u]⟩ lowerBackground where
  bassVoice := held
  upperVoice := u
  source := rfl
  bass := lowerBassReduction held rfl
  upper := {
    foreground := .join .right (span .right ⟨0,e4⟩ ⟨1,f4⟩ ⟨2,e4⟩) (.join .right (.event ⟨3,d4⟩) (.event ⟨4,c4⟩))
    retained := .join .right (.event ⟨2,e4⟩) (.join .right (.event ⟨3,d4⟩) (.event ⟨4,c4⟩))
    source := rfl
    steps := .cons (.left .right _ (.neighbor .right rfl (by decide))) (.refl _)
    target := rfl }
  simultaneous := by decide +kernel

private def retimedUpper : Voice := ⟨[.note e4 2, .note d4 1, .note c4 1]⟩

/-- Retiming E4–D4–C4 keeps the same pitches and original score indices. -/
theorem retiming_same_notes : references retimedUpper = references early := rfl

/-- With the original bass and four beats in each voice, D4 now sounds with G2 on [2,3). -/
def retimedAnalysis : ScoreReduction ⟨[late, retimedUpper]⟩ lowerBackground where
  bassVoice := late
  upperVoice := retimedUpper
  source := rfl
  bass := lowerBassReduction late rfl
  upper := {
    foreground := .join .right (.event ⟨0,e4⟩) (.join .right (.event ⟨1,d4⟩) (.event ⟨2,c4⟩))
    retained := _
    source := rfl
    steps := .refl _
    target := rfl }
  simultaneous := by decide +kernel

/-- These voices individually have the exact background pitch lists. D4 stops where G2
starts, so their original half-open intervals never overlap. No reduction to this Ursatz exists. -/
theorem rejects_disjoint_dominant : ¬ Nonempty (ScoreReduction ⟨[late,early]⟩ lowerBackground) := by
  rintro ⟨⟨bass,upper,source,br,ur,sync⟩⟩
  change [late,early] = [bass,upper] at source
  simp only [List.cons.injEq,and_true] at source
  obtain ⟨rfl,rfl⟩ := source
  rw [br.indices_of_equal_length rfl,ur.indices_of_equal_length rfl] at sync
  exact (by decide +kernel : ¬ ((references late).map NoteRef.index |>.zip ((references early).map NoteRef.index)).Sublist (alignedIndices late early)) sync

/-- Reusing the second E4 in the arpeggiated score would borrow the simultaneity of the
first E4: the bass is F3 at the second E4. -/
theorem rejects_repeated_pitch_substitution : ¬ ([0,3,4].zip [2,3,4]).Sublist (alignedIndices b u) := by decide +kernel

end ScoreExample
end Schenker
end Musiclib.Syntax
