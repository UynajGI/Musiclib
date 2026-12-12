import Core.Time
import Mathlib.Algebra.Order.Ring.NNRat

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

def pitches (v : Voice) : List SpelledPitch := v.events.filterMap fun e ↦
  match e with
  | .note p _ => some p
  | .rest _ => none

def sounded (v : Voice) : Bool := !v.events.isEmpty && v.events.all fun e ↦
  match e with
  | .note _ d => decide (0 < d)
  | .rest _ => false

def span (v : Voice) := Voice.elapsed v.events

def join (a b : Voice) : Voice := ⟨a.events ++ b.events⟩

theorem span_join (a b : Voice) : span (join a b) = span a + span b :=
  Voice.elapsed_append _ _

def intervals (v : Voice) : List Interval :=
  (pitches v).zipWith Interval.between (pitches v).tail

def contour (v : Voice) : List ℤ := (intervals v).map fun i ↦ i.chromatic.sign

theorem contour_length (v : Voice) : (contour v).length = (pitches v).length - 1 := by
  simp only [contour, List.length_map, intervals, List.length_zipWith, List.length_tail]
  omega

def highPoints (v : Voice) : List ℕ :=
  let xs := (pitches v).map SpelledPitch.chromatic
  xs.zipIdx.filterMap fun x ↦ if xs.all (· ≤ x.1) then some x.2 else none

def singleClimax (v : Voice) : Bool :=
  match highPoints v with
  | [i] => decide (0 < i ∧ i + 1 < (pitches v).length)
  | _ => false

abbrev Large (p q : SpelledPitch) :=
  (p.diatonic + 3 ≤ q.diatonic ∧ p.chromatic + 3 ≤ q.chromatic) ∨
  (q.diatonic + 3 ≤ p.diatonic ∧ q.chromatic + 3 ≤ p.chromatic)

abbrev Recovered (p q r : SpelledPitch) :=
  (p.chromatic < q.chromatic ∧ r.diatonic + 1 = q.diatonic ∧
    1 ≤ q.chromatic - r.chromatic ∧ q.chromatic - r.chromatic ≤ 2) ∨
  (q.chromatic < p.chromatic ∧ q.diatonic + 1 = r.diatonic ∧
    1 ≤ r.chromatic - q.chromatic ∧ r.chromatic - q.chromatic ≤ 2)

theorem recovery_inside {p q r : SpelledPitch} (h : Large p q) (hr : Recovered p q r) :
    (p.chromatic < r.chromatic ∧ r.chromatic < q.chromatic) ∨
    (q.chromatic < r.chromatic ∧ r.chromatic < p.chromatic) := by
  unfold Large at h
  unfold Recovered at hr
  omega

def checkLeaps (p : SpelledPitch) : List SpelledPitch → Bool
  | [] => true
  | q :: qs =>
    let ok := match qs with
      | [] => !decide (Large p q)
      | r :: _ => decide (Large p q → Recovered p q r)
    ok && checkLeaps q qs

def compensated (v : Voice) : Bool :=
  match pitches v with
  | [] => false
  | p :: ps => sounded v && checkLeaps p ps

def relative (tonic p : SpelledPitch) : ℤ × ℤ :=
  ((p.diatonic - tonic.diatonic) % 7, (p.chromatic - tonic.chromatic) % 12)

inductive Tendency where
  | leadingTone | dominantSeventh
  deriving DecidableEq, Repr

def tendency (tonic p : SpelledPitch) : Option Tendency :=
  if relative tonic p = (6, 11) then some .leadingTone
  else if relative tonic p = (3, 5) then some .dominantSeventh
  else none

def Tendency.step : Tendency → Interval
  | .leadingTone => ⟨1, 1⟩
  | .dominantSeventh => ⟨-1, -1⟩

def resolves (tonic p q : SpelledPitch) : Bool :=
  match tendency tonic p with
  | some t => decide (Interval.between p q = t.step)
  | none => false

theorem resolves_target (tonic p : SpelledPitch) (t : Tendency) (h : tendency tonic p = some t) :
    resolves tonic p (t.step.applyTo p) = true := by
  simp [resolves, h]

structure Tension where
  tendency : Option Tendency
  leap : Bool
  deriving DecidableEq, Repr

def Tension.load (t : Tension) : ℕ := t.tendency.isSome.toNat + t.leap.toNat

def tension (tonic p q : SpelledPitch) : Tension := ⟨tendency tonic q, decide (Large p q)⟩

def tensionCurve (tonic : SpelledPitch) (v : Voice) : List ℕ :=
  match pitches v with
  | [] => []
  | p :: ps => (tendency tonic p).isSome.toNat ::
      ((p :: ps).zipWith (tension tonic) ps).map Tension.load

theorem load_bound (t : Tension) : t.load ≤ 2 := by
  unfold Tension.load
  cases t.tendency.isSome <;> cases t.leap <;> decide

section
private def arc : Voice :=
  ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.G,0,4⟩ 1, .note ⟨.F,0,4⟩ 1, .note ⟨.E,0,4⟩ 1]⟩

private def repeated : Voice :=
  ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.G,0,4⟩ 1, .note ⟨.G,0,4⟩ 1, .note ⟨.E,0,4⟩ 1]⟩

example : contour arc = [1,-1,-1] ∧ highPoints arc = [1] ∧ singleClimax arc = true ∧
    compensated arc = true ∧ tensionCurve ⟨.C,0,4⟩ arc = [0,1,1,0] := by decide +kernel

example : highPoints repeated = [1,2] ∧ singleClimax repeated = false ∧
    compensated repeated = false := by decide +kernel

example : resolves ⟨.C,0,4⟩ ⟨.B,0,4⟩ ⟨.C,0,5⟩ = true ∧
    resolves ⟨.C,0,4⟩ ⟨.B,0,4⟩ ⟨.B,1,4⟩ = false ∧
    resolves ⟨.C,0,4⟩ ⟨.F,0,4⟩ ⟨.E,0,4⟩ = true := by decide +kernel
end

end Musiclib.Syntax.Phrase
