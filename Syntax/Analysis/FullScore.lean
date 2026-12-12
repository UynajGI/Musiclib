import Syntax.Analysis.Continuity

namespace Musiclib.Syntax.Analysis.FullScore
open Musiclib.Core

structure Run where
  pitch : Option SpelledPitch
  length : ℕ

structure Cell where
  index : ℕ
  pitch : Option SpelledPitch
  onset : Bool

structure Slice where
  soprano : Cell
  alto : Cell
  tenor : Cell
  bass : Cell

def expand (xs : List Run) : List Cell :=
  xs.zipIdx.flatMap fun x ↦ (List.range x.1.length).map fun n ↦
    ⟨x.2,x.1.pitch,n == 0⟩

def grid (s a t b : List Run) : List Slice :=
  ((expand s).zip (expand a)).zipWith (fun x y ↦ ⟨x.1,x.2,y.1,y.2⟩)
    ((expand t).zip (expand b))

def change (x : Slice) := x.soprano.onset || x.alto.onset || x.tenor.onset || x.bass.onset

def outer (x : Slice) :=
  (x.soprano.onset && x.soprano.pitch.isSome) || (x.bass.onset && x.bass.pitch.isSome)

def pillars (x : Slice) : Bool :=
  x.soprano.onset && x.bass.onset && x.soprano.pitch.any (fun p ↦ x.bass.pitch.any fun q ↦
    decide (q.chromatic ≤ p.chromatic ∧ (p.chromatic - q.chromatic) % 12 ∈ [0,3,4,7,8,9]))

abbrev Location := ℕ × ℕ × ℕ × ℕ × ℕ

def locate (x : Slice × ℕ) : Location :=
  (x.2,x.1.soprano.index,x.1.alto.index,x.1.tenor.index,x.1.bass.index)

def levels (xs : List Slice) : List Location × List Location × List Location :=
  let front := xs.zipIdx.filter fun x ↦ change x.1
  let middle := front.filter fun x ↦ outer x.1
  (front.map locate,middle.map locate,(middle.filter fun x ↦ pillars x.1).map locate)

theorem nested (xs : List Slice) : (levels xs).2.2.Sublist (levels xs).2.1 ∧
    (levels xs).2.1.Sublist (levels xs).1 := by
  exact ⟨(List.filter_sublist).map locate,(List.filter_sublist).map locate⟩

def check (s a t b : List Run) (ticks : ℕ)
    (certificate : List Location × List Location × List Location) : Bool :=
  decide (0 < ticks) && [s,a,t,b].all (fun v ↦ (expand v).length == ticks &&
    v.all (fun e ↦ decide (0 < e.length))) &&
  !certificate.2.2.isEmpty && decide (levels (grid s a t b) = certificate)

theorem checked_layers {s a t b : List Run} {ticks : ℕ}
    {f m z : List Location} (h : check s a t b ticks (f,m,z) = true) :
    z.Sublist m ∧ m.Sublist f := by
  have eq : levels (grid s a t b) = (f,m,z) := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  simpa only [eq] using nested (grid s a t b)

private def run (l : Letter) (o : ℤ) (n : ℕ) : Run := ⟨some ⟨l,0,o⟩,n⟩

theorem intervening_alto :
    let s := [run .E 4 2]
    let a := [run .C 4 1,run .B 3 1]
    let t := [run .G 3 2]
    let b := [run .C 3 2]
    let x : Location := (0,0,0,0,0)
    check s a t b 2 ([x,(1,0,1,0,0)],[x],[x]) = true ∧
    check s a t b 2 ([x],[x],[x]) = false := by decide +kernel

end Musiclib.Syntax.Analysis.FullScore
