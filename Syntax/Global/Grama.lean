import Syntax.Global.Raga
import Mathlib.Tactic.FieldSimp

namespace Musiclib.Syntax.Global.Raga

def outgoing : List ℕ := [3,2,4,4,3,2,4]
def incoming : List ℕ := [4,3,2,4,4,3,2]
def madhyama : List ℕ := [3,2,4,3,4,2,4]

theorem grama_counts : incoming.tail ++ [4] = outgoing ∧
    outgoing.scanl (· + ·) 0 = [0,3,5,9,13,16,18,22] ∧
    madhyama.scanl (· + ·) 0 = [0,3,5,9,12,16,18,22] ∧
    outgoing.sum = 22 ∧ madhyama.sum = 22 := by decide

def positions (m : Bool) : Fin 8 → Degree :=
  if m then ![0,3,5,9,12,16,18,22] else ![0,3,5,9,13,16,18,22]

theorem pa_change : (∀ i, frequency (positions true i) = frequency (positions false i) ↔
    i ≠ 4) ∧ frequency (positions false 4) = 3/2 ∧ frequency (positions true 4) = 64/45 ∧
    frequency 1 / frequency 0 = 256/243 ∧ frequency 2 / frequency 1 = 81/80 := by
  decide +kernel

theorem index_order {f g : Degree → ℚ} (hf : StrictMono f) (hg : StrictMono g)
    (i j : Degree) : f i < f j ↔ g i < g j := hf.lt_iff_lt.trans hg.lt_iff_lt.symm

theorem intervals {f g : Degree → ℚ} (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    (∀ i j, f i / f j = g i / g j) ↔ ∃ c : ℚ, 0 < c ∧ ∀ i, g i = c * f i := by
  constructor
  · intro h
    refine ⟨g 0 / f 0, div_pos (hg 0) (hf 0), fun i ↦ ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff (hf 0).ne', mul_comm (g 0)]
    exact ((div_eq_div_iff (hf 0).ne' (hg 0).ne').mp (h i 0)).symm
  · rintro ⟨c, hc, e⟩ i j
    rw [e i, e j, mul_div_mul_left _ _ hc.ne']

structure Grammar (Q : Type) where
  start : Q
  finish : Q → Bool
  edge : Q → Degree → Q → Bool

variable {Q : Type} (G : Grammar Q)

inductive Route : Q → List Degree → Prop where
  | halt (q) : G.finish q = true → Route q []
  | step {q x r xs} : G.edge q x r = true → Route r xs → Route q (x :: xs)

def check (states : List Q) : Q → List Degree → Bool
  | q, [] => G.finish q
  | q, x :: xs => states.any fun r ↦ G.edge q x r && check states r xs

theorem check_iff (states : List Q) (allQ : ∀ q, q ∈ states) (q : Q) (xs : List Degree) :
    check G states q xs = true ↔ Route G q xs := by
  induction xs generalizing q with
  | nil =>
    constructor
    · exact Route.halt q
    · intro h; cases h with | halt _ e => exact e
  | cons x xs ih =>
    simp only [check, List.any_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨r, _, e, p⟩; exact .step e p
    · intro h; cases h with | step e p => exact ⟨_, allQ _, e, p⟩

abbrev State := Option Degree × Bool × List Degree

def advance (R : RuleSet) (banned : List (Degree × Degree)) (s : State) (x : Degree) :
    Option State :=
  let ok := match s.1 with
    | none => decide (x ∈ R.aroha ∨ x ∈ R.avaroha)
    | some y => (legal R [y,x] || (y == x && x == R.vadi)) && decide ((y,x) ∉ banned)
  let seen := s.2.2 ++ [x]
  let recent := seen.drop (seen.length - R.pakad.length)
  if ok then some (some x, s.2.1 || decide (recent = R.pakad), recent)
  else none

def directed (R : RuleSet) (ban : List (Degree × Degree)) : Grammar State where
  start := (none,false,[])
  finish s := s.2.1 && s.1 == some R.vadi
  edge s x t := decide (advance R ban s x = some t)

def run (R : RuleSet) (ban : List (Degree × Degree)) : State → List Degree → Bool
  | s, [] => (directed R ban).finish s
  | s, x :: xs => (advance R ban s x).any fun t ↦ run R ban t xs

theorem run_iff (R : RuleSet) (ban : List (Degree × Degree)) (s : State) (xs : List Degree) :
    run R ban s xs = true ↔ Route (directed R ban) s xs := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact Route.halt s
    · intro h; cases h with | halt _ e => exact e
  | cons x xs ih =>
    constructor
    · intro h
      cases e : advance R ban s x with
      | none => simp [run, e] at h
      | some t =>
        exact .step (r := t) (by simpa [directed] using e)
          ((ih t).mp (by simpa [run, e] using h))
    · intro h
      cases h with
      | @step _ _ t _ e p =>
        have a : advance R ban s x = some t := by simpa [directed] using e
        simpa [run, a] using (ih t).mpr p

theorem turn : run exampleRule [] (none,false,[]) [7,13,9,7,7] = true ∧
    run exampleRule [(13,9)] (none,false,[]) [7,13,9,7,7] = false := by decide +kernel

def undirected (R : RuleSet) (x y : Degree) := legal R [x,y] || legal R [y,x]

theorem forget_iff (R S : RuleSet) : undirected R = undirected S ↔
    ∀ x y, (legal R [x,y] = true ∨ legal R [y,x] = true) ↔
      (legal S [x,y] = true ∨ legal S [y,x] = true) := by
  constructor
  · intro h x y
    have e := congrArg (fun f : Degree → Degree → Bool ↦ f x y) h
    simpa only [undirected, Bool.or_eq_true] using (Bool.eq_iff_iff.mp e)
  · intro h
    funext x y
    apply Bool.eq_iff_iff.mpr
    simpa only [undirected, Bool.or_eq_true] using h x y

def reversedRule : RuleSet :=
  ⟨[0,4,7,9,13,16,22],[22,16,13,7,4,0],7,13,[13,7],by decide⟩

set_option maxHeartbeats 1000000 in
theorem direction_loss : undirected exampleRule = undirected reversedRule ∧
    legal exampleRule [7,13] = true ∧ legal reversedRule [7,13] = false ∧
    (exampleRule.aroha ++ exampleRule.avaroha).toFinset =
      (reversedRule.aroha ++ reversedRule.avaroha).toFinset := by
  refine ⟨?_, by decide, by decide, by decide +kernel⟩
  rw [forget_iff]
  decide +kernel

end Musiclib.Syntax.Global.Raga
