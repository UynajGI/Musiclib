import Syntax.Harmony.Routes
import Syntax.Harmony.Continuo
import Syntax.Analysis.FullScore

namespace Musiclib.Syntax.Harmony.Bach
open Musiclib.Core Musiclib.Syntax.Schenker.SATB.R278

def keyE : Key := ⟨⟨.E,0,3⟩,.major⟩
def keyA : Key := ⟨⟨.A,0,2⟩,.major⟩

private def halfBeat := NNRat.divNat 1 2

def columns : List Column :=
  [⟨halfBeat,0,0,.plain 5⟩,⟨halfBeat,0,0,.carry⟩,⟨1,4,0,.stack [fourth,fifth]⟩,
   ⟨halfBeat,4,0,.plain 5⟩,⟨halfBeat,4,0,.plain 7⟩,⟨1,0,0,.plain 5⟩]

def present (s : Score) (k : Key) (xs : List Column) :=
  (transcribe k none xs).any fun plan ↦ (readScore s plan).any fun ms ↦
    ms.all fun m ↦ satisfiesFigures m.label m.notes

def fourthTest (strict : Bool) :=
  (transcribe keyE none columns).any fun plan ↦ (readScore score plan).any fun ms ↦
    match ms with
    | [_,p,q,t,_,_] => suspension keyE p.notes q.notes t.notes &&
        (!strict || heldFourth score keyE p q t)
    | _ => false

set_option maxHeartbeats 2500000 in
theorem six_columns : present score keyE columns = true ∧ present score keyA columns = false ∧
    present score keyE (columns.take 4 ++ [⟨halfBeat,4,0,.plain 5⟩] ++ columns.drop 5) = false ∧
    fourthTest false = true ∧ fourthTest true = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

def accountsFor (a : Analysis) (v : Voicing) : Bool :=
  let tones := a.kind.tones a.key
  (a.kind.bass? a.key a.inversion).any (sameSpelling v.bass) &&
    tones.all (fun p ↦ v.pitches.any (sameSpelling p)) &&
    v.pitches.all (fun p ↦ tones.any (sameSpelling p))

def reading (a b : Analysis) :=
  Examples.extended.link a b && (readVoicing score (NNRat.divNat 5 2) 3).any (accountsFor a) &&
    (readVoicing score 3 4).any (accountsFor b)

set_option maxHeartbeats 1800000 in
theorem two_keys :
    let b7 : Analysis := ⟨keyE,.primary .V7,.root⟩
    let e : Analysis := ⟨keyE,.natural 0 .triad,.root⟩
    let applied : Analysis := ⟨keyA,.applied 4 .V7,.root⟩
    let goal : Analysis := ⟨keyA,.natural 4 .triad,.root⟩
    reading b7 e = true ∧ reading applied goal = true ∧ reading applied e = false ∧
      reading { b7 with inversion := .first } e = false ∧
      reading ⟨keyE,.primary .V,.root⟩ e = false := by
  decide +kernel

namespace Closing

def keyB : Key := ⟨⟨.B,0,2⟩,.major⟩

def voices (x : Musiclib.Syntax.Analysis.FullScore.Slice) : Option Voicing := do
  return ⟨← x.soprano.pitch, ← x.alto.pitch, ← x.tenor.pitch, ← x.bass.pitch⟩

def sounded := Musiclib.Syntax.Analysis.FullScore.R278.second.mapM voices

def inE : List Analysis :=
  [⟨keyE,.natural 0 .triad,.root⟩,⟨keyE,.applied 4 .V7,.first⟩,
   ⟨keyE,.natural 4 .triad,.root⟩,⟨keyE,.natural 0 .triad,.root⟩]

def inB : List Analysis :=
  [⟨keyB,.natural 3 .triad,.root⟩,⟨keyB,.primary .V7,.first⟩,
   ⟨keyB,.natural 0 .triad,.root⟩,⟨keyB,.natural 3 .triad,.root⟩]

def matchesPlan (plan : List Analysis) : Bool :=
  sounded.any fun xs ↦ xs.length == plan.length && adjacent Examples.extended.link plan &&
    (plan.zip xs).all fun pair ↦ accountsFor pair.1 pair.2

def atBeat (plan : List Analysis) (beat : ℕ) (form : Cadence) : Bool :=
  sounded.any fun xs ↦ (plan[beat - 1]?).any fun a ↦ (plan[beat]?).any fun b ↦
    (xs[beat]?).any fun v ↦ cadence form a b v.soprano

def bassFigures (raise : ℤ) : List BassLine :=
  [⟨keyE,0,0,[third,fifth]⟩,⟨keyE,3,raise,[third,fifth,sixth]⟩,
   ⟨keyE,4,0,[third,fifth]⟩,⟨keyE,0,0,[third,fifth]⟩]

def figuresAtBeats (raise : ℤ) : Bool :=
  sounded.any fun xs ↦ xs.length == 4 &&
    ((bassFigures raise).zip xs).all fun pair ↦ satisfiesFigures pair.1 pair.2

set_option maxHeartbeats 2600000 in
theorem interpretations : matchesPlan inE = true ∧ matchesPlan inB = true ∧
    atBeat inE 3 .perfectAuthentic = true ∧ atBeat inB 3 .perfectAuthentic = false ∧
    atBeat inB 2 .imperfectAuthentic = true ∧ atBeat inE 2 .imperfectAuthentic = false ∧
    figuresAtBeats 1 = true ∧ figuresAtBeats 0 = false ∧
    matchesPlan (inE.take 2 ++ inB.drop 2) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def origin : Fin 4 → ℕ := ![46,55,53,56]

def score : Score := ⟨[
  ⟨[.note ⟨.G,1,4⟩ 1,.note ⟨.F,1,4⟩ 2,.note ⟨.E,0,4⟩ 1]⟩,
  ⟨[.note ⟨.E,0,4⟩ 1,.note ⟨.E,0,4⟩ 1,.note ⟨.D,1,4⟩ 1,.note ⟨.B,0,3⟩ 1]⟩,
  ⟨[.note ⟨.B,0,3⟩ 1,.note ⟨.C,1,4⟩ 1,.note ⟨.B,0,3⟩ halfBeat,.note ⟨.A,0,3⟩ halfBeat,
    .note ⟨.G,1,3⟩ 1]⟩,
  ⟨[.note ⟨.E,0,3⟩ 1,.note ⟨.A,1,2⟩ 1,.note ⟨.B,0,2⟩ 1,.note ⟨.E,0,3⟩ 1]⟩]⟩

def figures (penultimate : Numeral) : List Column :=
  [⟨1,0,0,.plain 5⟩,⟨1,3,1,.stack [third,fifth,sixth]⟩,⟨halfBeat,4,0,.plain 5⟩,
   ⟨halfBeat,4,0,penultimate⟩,⟨1,0,0,.plain 5⟩]

def plan (penultimate : Dominant) : List (Duration × Analysis) :=
  [(1,⟨keyE,.natural 0 .triad,.root⟩),(1,⟨keyE,.applied 4 .V7,.first⟩),
   (halfBeat,⟨keyE,.natural 4 .triad,.root⟩),(halfBeat,⟨keyE,.primary penultimate,.root⟩),
   (1,⟨keyE,.natural 0 .triad,.root⟩)]

def functions (penultimate : Dominant) : Bool :=
  (readScore Closing.score (plan penultimate)).any fun xs ↦
    xs.all (fun m ↦ accountsFor m.label m.notes) &&
    adjacent Examples.extended.link (xs.map Moment.label) && endsWithCadence .perfectAuthentic xs

def finalMotion : Bool :=
  (readScore Closing.score (plan .V7)).any fun xs ↦
    match xs.reverse with
    | y :: x :: _ =>
      let a : Motion := ⟨x.notes.alto,y.notes.alto⟩
      let t : Motion := ⟨x.notes.tenor,y.notes.tenor⟩
      a == ⟨⟨.D,1,4⟩,⟨.B,0,3⟩⟩ && t == ⟨⟨.A,0,3⟩,⟨.G,1,3⟩⟩ &&
        !leadingResolution x.label y.label a && seventhResolution x.label y.label t &&
        !tendencies x.label y.label x.notes y.notes
    | _ => false

set_option maxHeartbeats 3800000 in
theorem five_columns : present Closing.score keyE (figures (.plain 7)) = true ∧
    present Closing.score keyE (figures (.plain 5)) = false ∧
    functions .V7 = true ∧ functions .V = false ∧ finalMotion = true ∧
    Examples.extended.progression Closing.score (plan .V7) = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def home : District :=
  let c := diatonic keyE 0 .triad
  ⟨keyE,[(1,⟨⟨keyE,.natural 0 .triad,.root⟩,.stay⟩)],.event ⟨c.root,c.third,c.fifth⟩⟩

def away (pivotDegree : Degree) : District :=
  let enter : Analysis := ⟨keyB,.natural pivotDegree .triad,.root⟩
  ⟨keyB,[(1,⟨⟨keyB,.primary .V7,.first⟩,.common enter⟩),
         (halfBeat,⟨⟨keyB,.natural 0 .triad,.root⟩,.stay⟩)],Examples.closingTree keyB⟩

def back : District :=
  let enter : Analysis := ⟨keyE,.natural 4 .triad,.root⟩
  ⟨keyE,[(halfBeat,⟨⟨keyE,.primary .V7,.root⟩,.common enter⟩),
         (1,⟨⟨keyE,.natural 0 .triad,.root⟩,.stay⟩)],Examples.closingTree keyE⟩

def districtTransitions (d : Degree) : Bool :=
  let itineraryPlan := [home,away d,back].flatMap District.plan
  (readScore Closing.score itineraryPlan).any fun xs ↦
    match xs with
    | [a,b,c,e,f] =>
        xs.all (fun m ↦ accountsFor m.label.harmony m.notes) &&
        transition chorale a b && transition chorale b c && transition chorale c e &&
        !transition chorale e f && confirmed b c && confirmed e f &&
        !confirmations a false [b,c,e,f] && confirmations a true [b,c,e,f]
    | _ => false

set_option maxHeartbeats 4500000 in
theorem change_of_key : relation keyE keyB = .near ∧ [home,away 3,back].all District.check = true ∧
    districtTransitions 3 = true ∧ districtTransitions 0 = false ∧
    route chorale Closing.score home [away 3,back] true = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Closing

namespace FinalPhrase
open Musiclib.Syntax.Analysis

def origin : Fin 4 → ℕ := ![41,49,47,49]

def soprano : Voice :=
  ⟨[.note ⟨.E,0,5⟩ 1,.note ⟨.D,1,5⟩ 1,.note ⟨.C,1,5⟩ 1,.note ⟨.B,0,4⟩ 1,
    .note ⟨.A,0,4⟩ 1,.note ⟨.G,1,4⟩ 1,.note ⟨.F,1,4⟩ 2,.note ⟨.E,0,4⟩ 1]⟩

def bass : Voice :=
  ⟨[.note ⟨.C,1,3⟩ 1,.note ⟨.D,1,3⟩ 1,.note ⟨.E,1,3⟩ halfBeat,.note ⟨.F,2,3⟩ halfBeat,
    .note ⟨.G,1,3⟩ 1,.note ⟨.C,1,3⟩ halfBeat,.note ⟨.D,1,3⟩ halfBeat,.note ⟨.E,0,3⟩ 1,
    .note ⟨.A,1,2⟩ 1,.note ⟨.B,0,2⟩ 1,.note ⟨.E,0,3⟩ 1]⟩

def score : Score := ⟨[soprano,
  ⟨[.note ⟨.G,1,4⟩ 1,.note ⟨.F,2,4⟩ 1,.note ⟨.G,1,4⟩ 1,.note ⟨.G,1,4⟩ halfBeat,
    .note ⟨.F,1,4⟩ halfBeat,.note ⟨.E,0,4⟩ 1,.note ⟨.E,0,4⟩ 1,.note ⟨.E,0,4⟩ 1,
    .note ⟨.D,1,4⟩ 1,.note ⟨.B,0,3⟩ 1]⟩,
  ⟨[.note ⟨.C,1,4⟩ halfBeat,.note ⟨.B,0,3⟩ halfBeat,.note ⟨.A,1,3⟩ 1,.note ⟨.G,1,3⟩ 1,
    .note ⟨.D,1,4⟩ 1,.note ⟨.C,1,4⟩ 1,.note ⟨.B,0,3⟩ 1,.note ⟨.C,1,4⟩ 1,
    .note ⟨.B,0,3⟩ halfBeat,.note ⟨.A,0,3⟩ halfBeat,.note ⟨.G,1,3⟩ 1]⟩,bass]⟩

open Musiclib.Syntax.Schenker in
theorem octave_descent :
    (references soprano).map NoteRef.pitch = Hierarchy.degrees keyE .octave ∧
    ¬ Nonempty (Hierarchy.Fundamental keyE .octave bass soprano) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨d⟩
  have start : ((references bass).map NoteRef.pitch).head? ≠ some keyE.tonic := by
    decide +kernel
  apply start
  rw [d.bass.endpoints.1]
  rcases d.support with h | h <;> rw [h] <;> rfl

def figures (e f : ℤ) : List Column :=
  [⟨halfBeat,5,0,.plain 5⟩,⟨halfBeat,5,0,.plain 7⟩,⟨1,6,0,.stack [⟨2,1⟩,⟨4,1⟩]⟩,
   ⟨halfBeat,0,e,.plain 6⟩,⟨halfBeat,1,f,.stack [second,fifth]⟩,
   ⟨halfBeat,2,0,.plain 5⟩,⟨halfBeat,2,0,.plain 7⟩,⟨halfBeat,5,0,.plain 6⟩,
   ⟨halfBeat,6,0,.stack [second,fifth,seventh]⟩] ++ Closing.figures (.plain 7)

def keyGs : Key := ⟨⟨.G,1,3⟩,.minor⟩

def opening (localKey : Bool) : List Analysis :=
  if localKey then
    [⟨keyGs,.natural 3 .triad,.root⟩,⟨keyGs,.primary .V,.root⟩,
     ⟨keyGs,.borrowed 3 .triad,.first⟩,⟨keyGs,.natural 0 .triad,.root⟩]
  else
    [⟨keyE,.natural 5 .triad,.root⟩,⟨keyE,.applied 2 .V,.root⟩,
     ⟨keyE,.applied 1 .V,.first⟩,⟨keyE,.natural 2 .triad,.root⟩]

def plan (firstFour : List Analysis) (viaB : Bool) : List (Duration × Analysis) :=
  let tail := if viaB then
      [Closing.home,Closing.away 3,Closing.back].flatMap fun d ↦
        d.plan.map fun p ↦ (p.1,p.2.harmony)
    else Closing.plan .V7
  let iv : Analysis := ⟨keyE,.natural 3 .triad,.first⟩
  match firstFour with
  | [a,b,c,d] =>
      [(halfBeat,a),(halfBeat,a),(1,b),(halfBeat,c),(halfBeat,c),
       (halfBeat,d),(halfBeat,d),(halfBeat,iv),(halfBeat,iv)] ++ tail
  | _ => []

def comparison (firstFour : List Analysis) (viaB : Bool) : Bool :=
  (readScore FinalPhrase.score (plan firstFour viaB)).any fun xs ↦
    let members := xs.map fun m ↦ accountsFor m.label m.notes
    let triples := (xs.zip xs.tail).zip xs.tail.tail
    members == [true,false,true,true,false,true,false,true,false,true,true,true,true,true] &&
      !triples.any (fun t ↦ suspension keyE t.1.1.notes t.1.2.notes t.2.notes) &&
      endsWithCadence .perfectAuthentic xs

set_option maxRecDepth 8000 in
set_option maxHeartbeats 13000000 in
theorem fourteen_columns : present FinalPhrase.score keyE (figures 1 1) = true ∧
    present FinalPhrase.score keyE (figures 0 1) = false ∧
    present FinalPhrase.score keyE (figures 1 0) = false ∧
    comparison (opening true) false = true ∧ comparison (opening false) true = true ∧
    comparison ((opening true).set 2 ⟨keyGs,.natural 3 .triad,.first⟩) false = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

namespace BassReadings
open Musiclib.Syntax.Schenker

private def tone (i : Fin 11) : NoteRef := (references bass).get i

private def pair (a b : NoteRef) : IndexedMelody := .join .right (.event a) (.event b)

private def closing : IndexedMelody := span .right (tone 8) (tone 9) (tone 10)

private def tailBefore : IndexedMelody :=
  .join .right (span .right (tone 5) (tone 6) (tone 7)) closing

private def tailAfter : IndexedMelody := .join .right (pair (tone 5) (tone 7)) closing

private def reading (a b : IndexedMelody) (first : IndexedStep a b)
    (source : a.surface ++ tailBefore.surface = references bass) : Hierarchy.Reading bass where
  foreground := .join .right a tailBefore
  middle := [.join .right b tailBefore]
  background := .join .right b tailAfter
  source := source
  stages := .via (.cons (.left .right tailBefore first) (.refl _))
    (.finish (.cons (.right .right b (.left .right closing
      (.passing .right (a := tone 5) (b := tone 6) (c := tone 7) (by decide +kernel)))) (.refl _)))

def early : Hierarchy.Reading bass :=
  reading (.join .right (span .right (tone 0) (tone 1) (tone 2)) (pair (tone 3) (tone 4)))
    (.join .right (pair (tone 0) (tone 2)) (pair (tone 3) (tone 4)))
    (.left .right _ (.passing .right (by decide +kernel))) rfl

def late : Hierarchy.Reading bass :=
  reading (.join .right (pair (tone 0) (tone 1)) (span .right (tone 2) (tone 3) (tone 4)))
    (.join .right (pair (tone 0) (tone 1)) (pair (tone 2) (tone 4)))
    (.right .right _ (.passing .right (by decide +kernel))) rfl

def indices (r : Hierarchy.Reading bass) : List (List ℕ) :=
  (r.foreground :: (r.middle ++ [r.background])).map fun t ↦
    t.surface.map fun n ↦ origin 3 + n.index

theorem three_layers :
    indices early = [[49,50,51,52,53,54,55,56,57,58,59], [49,51,52,53,54,55,56,57,58,59],
      [49,51,52,53,54,56,57,58,59]] ∧
    indices late = [[49,50,51,52,53,54,55,56,57,58,59], [49,50,51,53,54,55,56,57,58,59],
      [49,50,51,53,54,56,57,58,59]] := ⟨rfl, rfl⟩

theorem no_support (k : Key) (r : Hierarchy.Reading bass) :
    ¬ Hierarchy.BassLine k (erase r.background).surface := by
  have different : ((references bass).map NoteRef.pitch).head? ≠
      ((references bass).map NoteRef.pitch).getLast? := by decide +kernel
  rw [r.endpoints.1, r.endpoints.2] at different
  rintro (h | h) <;> apply different <;> rw [h] <;> rfl

theorem no_fundamental (k : Key) (l : Hierarchy.Line) (upper : Voice) :
    ¬ Nonempty (Hierarchy.Fundamental k l bass upper) := by
  rintro ⟨d⟩
  exact no_support k d.bass d.support

end BassReadings
end FinalPhrase
end Musiclib.Syntax.Harmony.Bach
