import Syntax.Harmony.Routes
import Syntax.Harmony.Continuo
import Syntax.BachSATB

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

end Musiclib.Syntax.Harmony.Bach
