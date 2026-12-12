import Syntax.Traditions.Modal

namespace Musiclib.Syntax.Traditions.Persian

open Musiclib.Global.Maqam Modal

abbrev Melody := Phrase .quarter

def chahargah : List (PC .quarter) := [0, 3, 8, 10, 14, 17, 22]

theorem scale_intervals :
    ([3, 5, 2, 4, 3, 5, 2] : List ℕ).scanl (fun a b ↦ a + (b : PC .quarter)) 0 =
      chahargah ++ [0] := by decide +kernel

def opening : List (PC .quarter) := [17, 14, 17, 14, 17, 14, 17, 0, 17, 0]

def hasOpening (p : Melody) : Bool :=
  (List.range p.length).any fun i ↦ decide (((classes p).drop i).take opening.length = opening)

theorem opening_location {p : Melody} (h : hasOpening p = true) :
    ∃ i < p.length, ((classes p).drop i).take opening.length = opening := by
  simpa only [hasOpening, List.any_eq_true, List.mem_range, decide_eq_true_eq] using h

inductive Gusheh where
  | daramad | zabol | mokhalef

abbrev Radif := List Gusheh

def coreRoute : Radif := [.daramad, .zabol, .mokhalef]

def inMode (p : Melody) : Bool :=
  timed p && (classes p).all (fun k ↦ decide (k ∈ chahargah))

def characteristic (g : Gusheh) (p : Melody) : Bool :=
  match g with
  | .daramad => hasOpening p
  | .zabol => focus 8 p
  | .mokhalef => focus 17 p

def realizes (tonic : ℤ) (g : Gusheh) (p : Melody) : Bool :=
  let q := relative tonic p
  inMode q && characteristic g q

theorem different_centres {tonic : ℤ} {p : Melody}
    (hz : realizes tonic .zabol p = true) (hm : realizes tonic .mokhalef p = true) : False := by
  simp only [realizes, characteristic, Bool.and_eq_true] at hz hm
  have h := focus_unique hz.2 hm.2
  omega

def follows (tonic : ℤ) : Radif → List Melody → Bool
  | [], [] => true
  | g :: gs, p :: ps => realizes tonic g p && follows tonic gs ps
  | _, _ => false

theorem route_length {tonic : ℤ} {gs : Radif} {ps : List Melody}
    (h : follows tonic gs ps = true) : ps.length = gs.length := by
  induction gs generalizing ps with
  | nil => cases ps <;> simp_all [follows]
  | cons g gs ih =>
    cases ps with
    | nil => simp [follows] at h
    | cons p ps =>
      simp only [follows, Bool.and_eq_true] at h
      exact congrArg Nat.succ (ih h.2)

def forud (tonic : ℤ) (p : Melody) : Bool :=
  let q := relative tonic p
  inMode q && decide (1 < q.length ∧ (heights q).getLast? = some 0 ∧
    (heights q).Pairwise (· > ·))

def path (tonic : ℤ) (ps : List Melody) (cadence : Melody) : Bool :=
  follows tonic coreRoute ps && forud tonic cadence

theorem path_shift (tonic d : ℤ) (ps : List Melody) (cadence : Melody) :
    path (tonic + d) (ps.map (shift d)) (shift d cadence) = path tonic ps cadence := by
  have aux (gs : Radif) (qs : List Melody) :
      follows (tonic + d) gs (qs.map (shift d)) = follows tonic gs qs := by
    induction gs generalizing qs with
    | nil => cases qs <;> rfl
    | cons g gs ih => cases qs <;> simp [follows, realizes, ih]
  simp [path, aux, forud]

private def introPhrase : Melody :=
  [⟨0, 2⟩, ⟨-7, 1⟩, ⟨-10, 1⟩, ⟨-7, 1⟩, ⟨-10, 1⟩, ⟨-7, 1⟩, ⟨-10, 1⟩,
    ⟨-7, 1⟩, ⟨0, 2⟩, ⟨-7, 1⟩, ⟨0, 3⟩]
private def third : Melody := [⟨3, 1⟩, ⟨8, 2⟩, ⟨10, 1⟩, ⟨8, 2⟩]
private def sixth : Melody := [⟨14, 1⟩, ⟨17, 2⟩, ⟨14, 1⟩, ⟨17, 3⟩]
private def closing : Melody := [⟨14, 1⟩, ⟨10, 1⟩, ⟨8, 1⟩, ⟨3, 1⟩, ⟨0, 3⟩]

theorem path_example : path 0 [introPhrase, third, sixth] closing = true := by decide +kernel

theorem path_counterexamples :
    path 0 [introPhrase, sixth, third] closing = false ∧
    forud 0 [⟨8, 1⟩, ⟨4, 1⟩, ⟨0, 3⟩] = false ∧
    forud 0 [⟨8, 1⟩, ⟨3, 1⟩] = false ∧
    realizes 0 .zabol [⟨3, 3⟩, ⟨8, 1⟩, ⟨10, 1⟩, ⟨8, 1⟩] = false := by
  decide +kernel

end Musiclib.Syntax.Traditions.Persian
