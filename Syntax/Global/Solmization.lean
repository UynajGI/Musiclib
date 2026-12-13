import Core.Pitch

namespace Musiclib.Syntax.Solmization
open Musiclib.Core

inductive Hex where
  | natural | soft | hard
  deriving DecidableEq

inductive Syllable where
  | ut | re | mi | fa | sol | la
  deriving DecidableEq

def root : Hex → SpelledPitch
  | .natural => ⟨.C,0,4⟩
  | .soft => ⟨.F,0,4⟩
  | .hard => ⟨.G,0,4⟩

def offset : Syllable → Interval
  | .ut => ⟨0,0⟩ | .re => ⟨1,2⟩ | .mi => ⟨2,4⟩
  | .fa => ⟨3,5⟩ | .sol => ⟨4,7⟩ | .la => ⟨5,9⟩

abbrev State := Hex × Syllable

def pitch (x : State) := (offset x.2).applyTo (root x.1)

theorem syllable_unique (h : Hex) {i j : Syllable} (eq : pitch (h,i) = pitch (h,j)) : i = j := by
  have k := congrArg (Interval.between (root h)) eq
  simp only [pitch,Interval.between_applyTo] at k
  revert k
  cases i <;> cases j <;> decide

def syllables : List Syllable := [.ut,.re,.mi,.fa,.sol,.la]

def states := [Hex.natural,.soft,.hard].flatMap fun h ↦ syllables.map (h,·)

theorem exhaustive (x : State) : x ∈ states := by
  obtain ⟨h,i⟩ := x
  cases h <;> cases i <;> decide

def permitted : Option SpelledPitch → State → Bool
  | none, _ => true
  | some p, x => (syllables.map fun i ↦ pitch (x.1,i)).contains p

def pivot : Option SpelledPitch → State → Prop
  | none, _ => True
  | some p, x => ∃ i, pitch (x.1,i) = p

theorem pivot_iff (q : Option SpelledPitch) (x : State) : permitted q x = true ↔ pivot q x := by
  cases q with
  | none => exact iff_of_true rfl trivial
  | some p =>
    have all (i : Syllable) : i ∈ syllables := by cases i <;> decide
    simp [permitted,pivot,all]

def legal : Option SpelledPitch → List SpelledPitch → List State → Prop
  | _, [], xs => xs = []
  | _, _ :: _, [] => False
  | q, p :: ps, x :: xs => pitch x = p ∧ pivot q x ∧ legal (some p) ps xs

def paths : Option SpelledPitch → List SpelledPitch → List (List State)
  | _, [] => [[]]
  | q, p :: ps =>
    let next := states.filter fun x ↦ decide (pitch x = p) && permitted q x
    next.flatMap fun x ↦ (paths (some p) ps).map (x :: ·)

theorem mem_paths (q : Option SpelledPitch) (ps : List SpelledPitch) (xs : List State) :
    xs ∈ paths q ps ↔ legal q ps xs := by
  induction ps generalizing q xs with
  | nil => simp [paths,legal]
  | cons p ps ih =>
    cases xs <;> simp [paths,legal,exhaustive,pivot_iff,ih,and_assoc]
    rename_i x xs
    constructor
    · rintro ⟨a,b,hp,hv,hl,rfl⟩
      exact ⟨hp,hv,hl⟩
    rintro ⟨hp,hv,hl⟩
    exact ⟨x.1,x.2,hp,hv,hl,rfl⟩

theorem spells {q : Option SpelledPitch} {ps : List SpelledPitch} {xs : List State}
    (h : legal q ps xs) : xs.map pitch = ps := by
  induction ps generalizing q xs with
  | nil => rw [legal] at h; rw [h,List.map_nil]
  | cons p ps ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      rw [legal] at h
      rw [List.map_cons,h.1,ih h.2.2]

def check (ps : List SpelledPitch) (xs : List State) : Decidable (legal none ps xs) :=
  decidable_of_iff (xs ∈ paths none ps) (mem_paths ..)

theorem spelling : pitch (.soft,.fa) = ⟨.B,-1,4⟩ ∧ pitch (.hard,.mi) = ⟨.B,0,4⟩ ∧
    pitch (.soft,.fa) ≠ pitch (.hard,.mi) := by decide +kernel

theorem cases_of_mutation : paths none [] = [[]] ∧
    paths none [⟨.C,0,4⟩,⟨.D,0,4⟩,⟨.E,0,4⟩] =
      [[(.natural,.ut),(.natural,.re),(.natural,.mi)]] ∧
    paths none [⟨.B,-1,4⟩,⟨.B,0,4⟩] = [] ∧
    (paths none [⟨.G,0,4⟩,⟨.A,0,4⟩,⟨.G,0,4⟩]).length = 27 := by decide +kernel

end Musiclib.Syntax.Solmization
