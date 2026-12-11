import Syntax.Schenker
import Syntax.RuleSet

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
  bassbrechung : bass.surface = [k.tonic, Interval.applyTo ⟨4,7⟩ k.tonic, k.tonic]

/-- Sounded pitches preserve the score's ordering and original spellings. -/
def sounding (v : Voice) : List SpelledPitch := v.events.filterMap fun e =>
  match e with | .rest _ => none | .note p _ => some p

/-- Every proposed structural sonority must occur simultaneously in the original two voices. -/
def sonorities (b u : Voice) : List (SpelledPitch × SpelledPitch) :=
  ((CounterpointInput.ofVoices b u).slices).filterMap fun s => do return (← s.cf.pitch, ← s.cp.pitch)

/-- Verify both foreground parses against the input score and contract them to an anchored Ursatz. -/
structure ScoreReduction (s : Score) {k : Key} (result : Ursatz k) where
  bassVoice : Voice
  upperVoice : Voice
  source : s.voices = [bassVoice, upperVoice]
  foregroundBass : Melody
  foregroundUpper : Melody
  fromBass : foregroundBass.surface = sounding bassVoice
  fromUpper : foregroundUpper.surface = sounding upperVoice
  bassSteps : Reduces foregroundBass result.bass
  upperSteps : Reduces foregroundUpper result.upper
  simultaneous : (result.bass.surface.zip result.upper.surface).Sublist (sonorities bassVoice upperVoice)

theorem ScoreReduction.retains {s : Score} {k : Key} {u : Ursatz k} (h : ScoreReduction s u) :
    u.upper.surface.Sublist (sounding h.upperVoice) ∧ u.bass.surface.Sublist (sounding h.bassVoice) :=
  ⟨h.fromUpper ▸ h.upperSteps.surface_sublist, h.fromBass ▸ h.bassSteps.surface_sublist⟩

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
   .join .right (.join .left (.event c) (.event g)) (.event c), rfl, rfl⟩

/-- The bass passing tone fills E–G in a C-major arpeggiation. The soprano has an upper neighbor.
The structural sonorities survive on beats 0, 3 and 4. -/
def analysis : ScoreReduction score background where
  bassVoice := b
  upperVoice := u
  source := rfl
  foregroundBass := .join .right (.join .left (.event c) (figure .right e f g)) (.event c)
  foregroundUpper := .join .right (figure .right e4 f4 e4) (.join .right (.event d4) (.event c4))
  fromBass := rfl
  fromUpper := rfl
  bassSteps := by
    exact .cons (.left .right _ (.right .left _ (.passing .right (by decide))))
      (.cons (.left .right _ (.arpeggiation .left (by decide))) (.refl _))
  upperSteps := .cons (.left .right _ (.neighbor .right (by decide))) (.refl _)
  simultaneous := by decide +kernel

end ScoreExample
end Schenker
end Musiclib.Syntax
