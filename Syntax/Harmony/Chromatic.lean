import Syntax.Harmony.Diatonic

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

inductive Dominant where
  | V | V7 | viiDim | viiHalfDim7 | viiDim7
  deriving DecidableEq, Repr

inductive Sixth where
  | italian | french | german
  deriving DecidableEq, Repr

inductive Kind where
  | natural (degree : Degree) (size : Size)
  | primary (form : Dominant)
  | applied (target : Degree) (form : Dominant)
  | borrowed (degree : Degree) (size : Size)
  | neapolitan
  | augmented (form : Sixth)
  deriving DecidableEq, Repr

def parallelKey (k : Key) : Key :=
  ⟨k.tonic, if k.mode = .major then .minor else .major⟩

theorem parallelKey_involutive (k : Key) : parallelKey (parallelKey k) = k := by
  cases k with
  | mk p m => cases m <;> rfl

def offset (p : SpelledPitch) (steps semitones : ℤ) : SpelledPitch :=
  Interval.applyTo ⟨steps, semitones⟩ p

def dominantChord (p : SpelledPitch) (form : Dominant) : Chord :=
  let atPitch := offset p
  match form with
  | .V | .V7 => ⟨atPitch 4 7, atPitch 6 11, atPitch 8 14,
      if form = .V7 then some (atPitch 10 17) else none⟩
  | _ => ⟨atPitch 6 11, atPitch 8 14, atPitch 10 17,
      match form with
      | .viiDim7 => some (atPitch 12 20)
      | .viiHalfDim7 => some (atPitch 12 21)
      | _ => none⟩

theorem dominant_has_leadingTone (p : SpelledPitch) (form : Dominant) :
    offset p 6 11 ∈ (dominantChord p form).tones := by
  cases form <;> simp [dominantChord, Chord.tones]

def Kind.tertian? (k : Key) : Kind → Option Chord
  | .natural d size => some (diatonic k d size)
  | .primary f => some (dominantChord k.tonic f)
  | .applied d f => some (dominantChord (scalePitch k d.val) f)
  | .borrowed d size => some (diatonic (parallelKey k) d size)
  | .neapolitan => some ⟨offset k.tonic 1 1, offset k.tonic 3 5, offset k.tonic 5 8, none⟩
  | .augmented _ => none

def sixthTones (k : Key) (f : Sixth) : List SpelledPitch :=
  let p := offset k.tonic
  [p 5 8, p 7 12, p 10 18] ++ match f with
    | .italian => []
    | .french => [p 8 14]
    | .german => [p 9 15]

theorem augmentedSixth_span (p : SpelledPitch) :
    (offset p 10 18).diatonic - (offset p 5 8).diatonic = 5 ∧
    (offset p 10 18).chromatic - (offset p 5 8).chromatic = 10 := by
  simp [offset, Interval.applyTo]

def Kind.tones (k : Key) (a : Kind) : List SpelledPitch :=
  match a with
  | .augmented f => sixthTones k f
  | _ => ((a.tertian? k).map Chord.tones).getD []

def Kind.bass? (k : Key) (a : Kind) (i : Inversion) : Option SpelledPitch :=
  match a with
  | .augmented _ => if i = .root then some (offset k.tonic 5 8) else none
  | _ => (a.tertian? k).bind fun c ↦ c.bass? i

def Kind.target? (k : Key) : Kind → Option SpelledPitch
  | .primary _ => some k.tonic
  | .applied d _ => some (scalePitch k d.val)
  | .natural d _ => if k.mode = .major ∧ (d = 4 ∨ d = 6) then some k.tonic else none
  | .borrowed d _ => if k.mode = .minor ∧ (d = 4 ∨ d = 6) then some k.tonic else none
  | _ => none

def Kind.region (k : Key) : Kind → Option Functional.Region
  | .natural d _ => ordinaryRegion k.mode d
  | .borrowed d _ => ordinaryRegion (parallelKey k).mode d
  | .primary _ | .applied _ _ => some .dominant
  | .neapolitan | .augmented _ => some .predominant

structure Analysis where
  key : Key
  kind : Kind
  inversion : Inversion
  deriving DecidableEq, Repr

def sameKey (k l : Key) : Bool := sameSpelling k.tonic l.tonic && k.mode == l.mode

def Analysis.valid (a : Analysis) : Bool :=
  (a.kind.bass? a.key a.inversion).isSome && match a.kind with
    | .applied d _ => d != 0 && (stackIntervals a.key.mode d).2.1 == 7 &&
        (a.kind.tones a.key).any (fun p ↦ !inKey a.key p)
    | .borrowed _ _ => (a.kind.tones a.key).any (fun p ↦ !inKey a.key p)
    | .neapolitan => a.inversion == .first
    | _ => true

def Analysis.tonic (a : Analysis) : Bool := a.kind == .natural 0 .triad

def Analysis.dominant (a : Analysis) : Bool :=
  match a.kind with
  | .primary .V | .primary .V7 => true
  | .natural 4 _ => a.key.mode == .major
  | .borrowed 4 _ => a.key.mode == .minor
  | _ => false

def Analysis.sixFour (a : Analysis) : Bool := a.tonic && a.inversion == .second

def Analysis.resolvesTo (a b : Analysis) : Bool :=
  match a.kind, b.kind with
  | .applied d _, .natural e _ => d == e
  | .applied 4 _, .primary .V | .applied 4 _, .primary .V7 => true
  | .applied _ _, _ => false
  | .augmented _, _ | .neapolitan, _ => b.dominant || b.sixFour
  | .natural 3 .triad, .natural 0 .triad | .borrowed 3 .triad, .natural 0 .triad => true
  | _, _ =>
    if a.sixFour then b.dominant else
    if b.sixFour then a.kind.region a.key == some .predominant else
    match a.kind.region a.key, b.kind.region b.key with
    | some f, some g => regionalStep f g
    | _, _ => false

def connects (a b : Analysis) : Bool :=
  a.valid && b.valid && sameKey a.key b.key && a.resolvesTo b

inductive Cadence where
  | perfectAuthentic | imperfectAuthentic | half | phrygianHalf | deceptive | plagal
  deriving DecidableEq, Repr

def Analysis.subdominant (a : Analysis) : Bool :=
  match a.kind with
  | .natural 3 .triad | .borrowed 3 .triad => true
  | _ => false

def Analysis.majorDominantTriad (a : Analysis) : Bool :=
  a.dominant && (a.kind.tertian? a.key).any (fun c ↦ c.seventh.isNone)

def cadence (form : Cadence) (a b : Analysis) (soprano : SpelledPitch) : Bool :=
  let authentic := a.dominant && b.tonic && !b.sixFour
  let perfect := a.inversion == .root && b.inversion == .root && sameSpelling soprano b.key.tonic
  let half := b.majorDominantTriad && b.inversion == .root && !a.dominant
  connects a b && (b.kind.tones b.key).any (sameSpelling soprano) && match form with
    | .perfectAuthentic => authentic && perfect
    | .imperfectAuthentic => authentic && !perfect
    | .half => half
    | .phrygianHalf => half && a.key.mode == .minor && a.kind == .natural 3 .triad &&
        a.inversion == .first
    | .deceptive => a.dominant && b.kind == .natural 5 .triad && b.inversion == .root
    | .plagal => a.subdominant && b.tonic && a.inversion == .root && b.inversion == .root

theorem authentic_disjoint (a b : Analysis) (p : SpelledPitch)
    (h : cadence .perfectAuthentic a b p = true) : cadence .imperfectAuthentic a b p = false := by
  simp only [cadence, Bool.and_eq_true] at h
  simp [cadence, h.2.2.1.1, h.2.2.1.2, h.2.2.2]

namespace Examples

def cMajor : Key := ⟨⟨.C,0,4⟩,.major⟩
def cMinor : Key := ⟨⟨.C,0,4⟩,.minor⟩
def gMajor : Key := ⟨⟨.G,0,4⟩,.major⟩

theorem applied_to_dominant :
    ([Dominant.V, .V7, .viiDim, .viiHalfDim7, .viiDim7].map fun f ↦
      ((Kind.applied 4 f).tones cMajor).map spelling) =
    [[(.D,0),(.F,1),(.A,0)], [(.D,0),(.F,1),(.A,0),(.C,0)],
     [(.F,1),(.A,0),(.C,0)], [(.F,1),(.A,0),(.C,0),(.E,0)],
     [(.F,1),(.A,0),(.C,0),(.E,-1)]] := by decide +kernel

theorem rejects_false_tonicization :
    connects ⟨cMajor,.applied 4 .V7,.root⟩ ⟨cMajor,.natural 0 .triad,.root⟩ = false := by
  decide +kernel

theorem minor_phrygian : cadence .phrygianHalf ⟨cMinor,.natural 3 .triad,.first⟩
    ⟨cMinor,.primary .V,.root⟩ ⟨.B,0,4⟩ = true := by decide +kernel

theorem minor_subtonic : (diatonic cMinor 4 .triad).third = ⟨.B,-1,4⟩ ∧
    (dominantChord cMinor.tonic .V).third = ⟨.B,0,4⟩ := by decide +kernel

theorem mixture : ((Kind.borrowed 3 .triad).tones cMajor).map spelling =
    [(.F,0),(.A,-1),(.C,0)] := by decide +kernel

theorem neapolitanSixth : Kind.bass? cMajor .neapolitan .first = some ⟨.F,0,4⟩ ∧
    ((Kind.neapolitan.tones cMajor).map spelling) = [(.D,-1),(.F,0),(.A,-1)] := by decide +kernel

end Examples
end Musiclib.Syntax.Harmony
