import Syntax.Harmony.Partimento

namespace Musiclib.Syntax.Harmony
open Musiclib.Core

inductive Numeral where
  | plain (n : Fin 8)
  | accidental (alteration : ℤ)
  | crossedSix
  | stack (fs : List Figure)
  | carry

def Numeral.expand (prior : Option BassLine) (k : Key) (d : Degree) (alt : ℤ) :
    Numeral → Option (List Figure)
  | .plain 0 | .plain 5 => some [third,fifth]
  | .plain 6 => some [third,sixth]
  | .plain 7 => some [third,fifth,seventh]
  | .plain _ => none
  | .accidental a => some [⟨2,a⟩,fifth]
  | .crossedSix => some [third,⟨5,1⟩]
  | .stack fs => if fs.isEmpty then none else some fs
  | .carry => do
    let b ← prior
    guard (sameKey k b.key && d == b.degree && alt == b.alteration)
    return b.intervals

structure Column where
  duration : Duration
  degree : Degree
  alter : ℤ
  sign : Numeral

def transcribe (k : Key) (prior : Option BassLine) :
    List Column → Option (List (Duration × BassLine))
  | [] => some []
  | x :: xs => do
    guard (0 < x.duration)
    let fs ← x.sign.expand prior k x.degree x.alter
    let b : BassLine := ⟨k,x.degree,x.alter,fs⟩
    return (x.duration,b) :: (← transcribe k (some b) xs)

def realizeColumns (r : Practice) (s : Score) (k : Key) (xs : List Column) : Bool :=
  (transcribe k none xs).any (figuredScore r s)

namespace Partimento

structure Edition where
  melodicAscent : Bool
  sharpenDescendingSixth : Bool
  cadentialFourth : Bool

def melodic : Edition := ⟨true,true,true⟩
def natural : Edition := ⟨false,false,false⟩

def minorBass (ed : Edition) (dir : Direction) (d : Degree) : ℤ :=
  if ed.melodicAscent && dir == .ascending && (d == 5 || d == 6) then 1 else 0

def minorFigures (ed : Edition) (dir : Direction) (d : Degree) : List Figure :=
  match d.val, dir with
  | 1, _ => [third,fourth,⟨5,1⟩]
  | 3, .descending => [second,⟨3,1⟩,sixth]
  | 4, _ => [⟨2,1⟩,fifth]
  | 5, .descending => [third,fourth,⟨5,if ed.sharpenDescendingSixth then 1 else 0⟩]
  | _, _ => octaveFigures dir d

def minorPlan (ed : Edition) (tonic : SpelledPitch) (dir : Direction) (unit : Duration) :
    List (Duration × BassLine) :=
  (List.finRange 8).map fun i ↦
    let d := octaveDegree dir i
    (unit,⟨⟨tonic,.minor⟩,d,minorBass ed dir d,minorFigures ed dir d⟩)

def minorScore (ed : Edition) (r : Practice) (s : Score) (tonic : SpelledPitch)
    (dir : Direction) (unit : Duration) : Bool :=
  (readScore s (minorPlan ed tonic dir unit)).any fun xs ↦
    figuredReading r xs && adjacent (fun x y ↦ walks dir x.notes y.notes) xs

theorem melodic_difference : ∀ d : Degree,
    minorBass melodic .ascending d ≠ minorBass melodic .descending d ↔ d = 5 ∨ d = 6 := by
  decide +kernel

def sequencePlan (k : Key) (cell : List (Duration × Degree × List Figure)) (byStep : Degree)
    (count : ℕ) : List (Duration × BassLine) :=
  (List.range count).flatMap fun (i : ℕ) ↦ cell.map fun x ↦
    (x.1,⟨k,x.2.1 + Fin.ofNat 7 i * byStep,0,x.2.2⟩)

def cadencePlan (ed : Edition) (k : Key) (unit : Duration) : List (Duration × BassLine) :=
  if ed.cadentialFourth then suspensionPlan k unit else
    [(unit,⟨k,4,0,[⟨2,if k.mode = .minor then 1 else 0⟩,fifth]⟩),
     (unit,⟨k,0,0,[third,fifth]⟩)]

def formula (ed : Edition) (r : Practice) (s : Score) (k : Key)
    (cell : List (Duration × Degree × List Figure)) (byStep : Degree) (count : ℕ)
    (unit : Duration) : Bool :=
  let plan := sequencePlan k cell byStep count ++ cadencePlan ed k unit
  decide (2 ≤ count) && byStep != 0 && !cell.isEmpty && (readScore s plan).any fun xs ↦
    figuredReading r xs && match xs.reverse with
      | u :: t :: rest =>
        tendencies ⟨k,.primary .V,.root⟩ ⟨k,.natural 0 .triad,.root⟩ t.notes u.notes &&
        (!ed.cadentialFourth || match rest with
          | q :: p :: _ => suspension k p.notes q.notes t.notes && heldFourth s k p q t
          | _ => false)
      | _ => false

namespace Examples
open Musiclib.Syntax.Harmony.Examples

theorem minor_variants :
    let asc := fun ed ↦ (minorPlan ed cMinor.tonic .ascending 1).map fun x ↦ spelling x.2.bass
    let desc := (minorPlan melodic cMinor.tonic .descending 1).map fun x ↦ spelling x.2.bass
    (asc melodic).drop 5 = [(.A,0),(.B,0),(.C,0)] ∧
    (asc natural).drop 5 = [(.A,-1),(.B,-1),(.C,0)] ∧
    desc.take 3 = [(.C,0),(.B,-1),(.A,-1)] := by decide +kernel

theorem bass_fifths :
    let xs := sequencePlan cMajor [(1,0,[third,fifth]),(1,3,[third,sixth])] 6 3
    xs.map (fun x ↦ x.2.degree) = [0,3,6,2,5,1] ∧
    (cadencePlan melodic cMinor 1).length = 4 ∧ (cadencePlan natural cMinor 1).length = 2 := by
  decide +kernel

theorem continuous_figures :
    realizeColumns chorale fourThree cMajor
      [⟨1,0,0,.plain 0⟩,⟨1,4,0,.stack [fourth,fifth]⟩,⟨1,4,0,.plain 5⟩,⟨1,0,0,.plain 5⟩] =
      true ∧
    realizeColumns chorale fourThree cMajor
      [⟨1,0,0,.plain 0⟩,⟨1,4,0,.stack [fourth,fifth]⟩,⟨1,4,0,.carry⟩,⟨1,0,0,.plain 5⟩] =
      false ∧ transcribe cMajor none [⟨1,0,0,.carry⟩] = none := by decide +kernel

end Examples
end Partimento
end Musiclib.Syntax.Harmony
