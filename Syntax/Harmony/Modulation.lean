import Syntax.Harmony.Score

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

def signature (k : Key) : ℤ :=
  let fifths : ℤ := match k.tonic.letter with
    | .C => 0 | .D => 2 | .E => 4 | .F => -1 | .G => 1 | .A => 3 | .B => 5
  fifths + 7 * k.tonic.alter - (if k.mode = .minor then 3 else 0)

inductive Relation where
  | same | respelling | parallel | relative | near | remote
  deriving DecidableEq, Repr

def relation (k l : Key) : Relation :=
  if sameKey k l then .same
  else if k.tonic.pitchClass = l.tonic.pitchClass then
    if k.mode = l.mode then .respelling else .parallel
  else if signature k = signature l then .relative
  else if (signature k - signature l).natAbs = 1 then .near
  else .remote

theorem remote_gap {k l : Key} (h : relation k l = .remote) :
    2 ≤ (signature k - signature l).natAbs := by
  unfold relation at h
  split_ifs at h <;> try contradiction
  omega

def sameSet (eqv : SpelledPitch → SpelledPitch → Bool) (xs ys : List SpelledPitch) : Bool :=
  xs.all (fun p ↦ ys.any (eqv p)) && ys.all (fun q ↦ xs.any (eqv q))

def sameClass (p q : SpelledPitch) : Bool := decide (p.pitchClass = q.pitchClass)

def sameCollection (eqv : SpelledPitch → SpelledPitch → Bool) (a b : Analysis) : Bool :=
  sameSet eqv (a.kind.tones a.key) (b.kind.tones b.key) &&
  (a.kind.bass? a.key a.inversion).any (fun p ↦ (b.kind.bass? b.key b.inversion).any (eqv p))

def respell (target p : SpelledPitch) : SpelledPitch :=
  ⟨target.letter, target.alter, (p.chromatic - target.letter.semitones - target.alter) / 12 - 1⟩

def respell? (notes : List SpelledPitch) (p : SpelledPitch) : Option SpelledPitch :=
  match notes.find? (sameClass p) with
  | none => none
  | some q => if (respell q p).chromatic = p.chromatic then some (respell q p) else none

def reinterpret (a : Analysis) (v : Voicing) : Option Voicing := do
  let retune := respell? (a.kind.tones a.key)
  return ⟨← retune v.soprano, ← retune v.alto, ← retune v.tenor, ← retune v.bass⟩

theorem respell_preserves_pitch {notes : List SpelledPitch} {p q : SpelledPitch}
    (h : respell? notes p = some q) : q.chromatic = p.chromatic := by
  unfold respell? at h
  cases hq : notes.find? (sameClass p) with
  | none => simp [hq] at h
  | some t =>
    by_cases he : (respell t p).chromatic = p.chromatic
    · simp [hq, he] at h
      subst q
      exact he
    · simp [hq, he] at h

inductive Boundary where
  | stay
  | direct
  | common (newReading : Analysis)
  | enharmonic (newReading : Analysis)
  deriving DecidableEq, Repr

structure Landmark where
  harmony : Analysis
  entry : Boundary
  deriving DecidableEq, Repr

def pivot (r : Practice) (a b reading : Analysis) (v w : Voicing) (enharmonic : Bool) : Bool :=
  let common := sameCollection sameSpelling a reading
  let valid := if enharmonic then !common && sameCollection sameClass a reading else common
  let change := if enharmonic then reinterpret reading v else some v
  valid && sameKey reading.key b.key && change.any (fun u ↦
    realization r reading u && partWriting r reading b u w)

def transition (r : Practice) (x y : Moment Landmark) : Bool :=
  let a := x.label.harmony
  let b := y.label.harmony
  let rel := relation a.key b.key
  match y.label.entry with
  | .stay => partWriting r a b x.notes y.notes
  | change => rel != .same && rel != .respelling && match change with
    | .direct => a.tonic && b.tonic && voiceLeading r x.notes y.notes
    | .common reading => pivot r a b reading x.notes y.notes false
    | .enharmonic reading => pivot r a b reading x.notes y.notes true
    | .stay => false

def confirmed (x y : Moment Landmark) : Bool :=
  let test := fun f ↦ cadence f x.label.harmony y.label.harmony y.notes.soprano
  test .perfectAuthentic || test .imperfectAuthentic

def confirmations (prev : Moment Landmark) (closed : Bool) : List (Moment Landmark) → Bool
  | [] => closed
  | x :: xs => if x.label.entry == .stay then confirmations x (closed || confirmed prev x) xs
    else closed && confirmations x false xs

def itinerary (xs : List (Moment Landmark)) : List Key :=
  (xs.filter fun x ↦ x.label.entry != .stay).map fun x ↦ x.label.harmony.key

structure Layout where
  home : Key
  destinations : List Key
  deriving DecidableEq, Repr

def Layout.returns (l : Layout) : Bool :=
  l.destinations.getLast?.any (sameKey l.home) && l.destinations.any (fun k ↦ !sameKey k l.home)

def layoutReading (r : Practice) (l : Layout) (xs : List (Moment Landmark)) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    let route := itinerary xs
    x.label.entry == .stay && sameKey l.home x.label.harmony.key && x.label.harmony.tonic &&
    route.length == l.destinations.length &&
    (route.zip l.destinations).all (fun ks ↦ sameKey ks.1 ks.2) &&
    xs.all (fun y ↦ realization r y.label.harmony y.notes) &&
    adjacent (transition r) xs && confirmations x false rest

def tonalLayout (r : Practice) (s : Score) (plan : List (Duration × Landmark))
    (l : Layout) : Bool :=
  (readScore s plan).any (layoutReading r l)

namespace Examples

def dbMajor : Key := ⟨⟨.D,-1,4⟩,.major⟩
def german : Analysis := ⟨cMajor,.augmented .german,.root⟩
def dbDominant : Analysis := ⟨dbMajor,.primary .V7,.root⟩
def dbTonic : Analysis := ⟨dbMajor,.natural 0 .triad,.root⟩
def germanNotes : Voicing := ⟨⟨.C,0,5⟩,⟨.F,1,4⟩,⟨.E,-1,4⟩,⟨.A,-1,2⟩⟩
def dbNotes : Voicing := ⟨⟨.D,-1,5⟩,⟨.F,0,4⟩,⟨.D,-1,4⟩,⟨.D,-1,3⟩⟩

theorem distant_enharmonic : relation cMajor dbMajor = .remote ∧
    realization chorale german germanNotes = true ∧ realization chorale dbTonic dbNotes = true ∧
    pivot chorale german dbTonic dbDominant germanNotes dbNotes true = true ∧
    pivot chorale german dbTonic dbDominant germanNotes dbNotes false = false := by decide +kernel

def pivotPlan : List (Duration × Landmark) :=
  [(1,⟨tonic,.stay⟩), (1,⟨dominantSeventh,.stay⟩), (1,⟨tonic,.stay⟩),
   (1,⟨⟨gMajor,.primary .V7,.root⟩,.common ⟨gMajor,.natural 3 .triad,.root⟩⟩),
   (1,⟨⟨gMajor,.natural 0 .triad,.root⟩,.stay⟩)]

private def line (ps : List SpelledPitch) : Voice := ⟨ps.map fun p ↦ .note p 1⟩

def toDominant : Score := ⟨[
  line [⟨.C,0,5⟩,⟨.B,0,4⟩,⟨.C,0,5⟩,⟨.C,0,5⟩,⟨.B,0,4⟩],
  line [⟨.E,0,4⟩,⟨.F,0,4⟩,⟨.E,0,4⟩,⟨.F,1,4⟩,⟨.G,0,4⟩],
  line [⟨.C,0,4⟩,⟨.D,0,4⟩,⟨.C,0,4⟩,⟨.A,0,3⟩,⟨.G,0,3⟩],
  line [⟨.C,0,3⟩,⟨.G,0,2⟩,⟨.C,0,3⟩,⟨.D,0,3⟩,⟨.G,0,2⟩]]⟩

set_option maxHeartbeats 1200000 in
theorem common_chord_score : tonalLayout chorale toDominant pivotPlan ⟨cMajor,[gMajor]⟩ = true := by
  decide +kernel

theorem rejects_wrong_destination :
    tonalLayout chorale toDominant pivotPlan ⟨cMajor,[dbMajor]⟩ = false := by decide +kernel

theorem direct_remote : transition chorale
    ⟨0,1,⟨tonic,.stay⟩,⟨⟨.E,0,4⟩,⟨.C,0,4⟩,⟨.G,0,3⟩,⟨.C,0,3⟩⟩⟩
    ⟨1,2,⟨dbTonic,.direct⟩,⟨⟨.D,-1,4⟩,⟨.A,-1,3⟩,⟨.F,0,3⟩,⟨.D,-1,3⟩⟩⟩ = true := by decide +kernel

end Examples
end Musiclib.Syntax.Harmony
