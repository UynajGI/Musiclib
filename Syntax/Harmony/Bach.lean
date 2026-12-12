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
end Musiclib.Syntax.Harmony.Bach
