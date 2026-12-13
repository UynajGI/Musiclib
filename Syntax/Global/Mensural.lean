import Core.Time
import Mathlib.Algebra.Order.Field.Rat

namespace Musiclib.Syntax.Mensural
open Musiclib.Core

inductive Rank where
  | modusMaior | modusMinor | tempus | prolatio
  deriving DecidableEq

inductive Level where
  | maxima | longa | brevis | semibrevis | minima
  deriving DecidableEq

def upper : Rank → Level
  | .modusMaior => .maxima | .modusMinor => .longa
  | .tempus => .brevis | .prolatio => .semibrevis

def lower : Rank → Level
  | .modusMaior => .longa | .modusMinor => .brevis
  | .tempus => .semibrevis | .prolatio => .minima

inductive Split where
  | binary | ternary
  deriving DecidableEq

def parts : Split → Duration
  | .binary => 2 | .ternary => 3

structure Context where
  division : Rank → Split
  minim : Duration
  positive : 0 < minim

abbrev Factor := {q : Duration // 0 < q}

def unit (c : Context) (l : Level) : Duration :=
  let s := parts (c.division .prolatio) * c.minim
  let b := parts (c.division .tempus) * s
  let a := parts (c.division .modusMinor) * b
  match l with
  | .maxima => parts (c.division .modusMaior) * a
  | .longa => a | .brevis => b | .semibrevis => s | .minima => c.minim

theorem adjacent (c : Context) (r : Rank) :
    unit c (upper r) = parts (c.division r) * unit c (lower r) := by cases r <;> rfl

theorem positive (c : Context) (l : Level) : 0 < unit c l := by
  have h (r : Rank) : 0 < parts (c.division r) := by cases c.division r <;> decide +kernel
  have s := mul_pos (h .prolatio) c.positive
  have b := mul_pos (h .tempus) s
  have a := mul_pos (h .modusMinor) b
  cases l
  · exact mul_pos (h .modusMaior) a
  · exact a
  · exact b
  · exact s
  exact c.positive

inductive Reading (c : Context) where
  | plain (l : Level)
  | imperfect (r : Rank) (h : c.division r = .ternary)
  | altered (r : Rank) (h : c.division r = .ternary)
  | proportion (l : Level) (ratio : Factor)

variable {c : Context}

def sign : Reading c → Level
  | .plain l | .proportion l _ => l
  | .imperfect r _ => upper r
  | .altered r _ => lower r

def value : Reading c → Duration
  | .plain l => unit c l
  | .imperfect r _ | .altered r _ => 2 * unit c (lower r)
  | .proportion l q => q.val * unit c l

theorem imperfection (r : Rank) (h : c.division r = .ternary) :
    value (.imperfect r h) + unit c (lower r) = unit c (upper r) := by
  rw [adjacent,h,value]
  change 2 * unit c (lower r) + unit c (lower r) = 3 * unit c (lower r)
  rw [show (3 : Duration) = 2 + 1 from by decide +kernel,add_mul,one_mul]

theorem alteration (r : Rank) (h : c.division r = .ternary) :
    value (.altered r h) = unit c (lower r) + unit c (lower r) := two_mul _

def modern (xs : List (Reading c)) : BeatTree := .group (xs.map fun x ↦ .beat (value x))

theorem total (xs : List (Reading c)) : (modern xs).duration = (xs.map value).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (value x + ·) ih

theorem append (xs ys : List (Reading c)) :
    (modern (xs ++ ys)).duration = (modern xs).duration + (modern ys).duration := by
  simp only [total,List.map_append,List.sum_append]

def subdivide (k : Split) (a : Reading c) : List (Reading c) :=
  match k with | .binary => [a,a] | .ternary => [a,a,a]

theorem replace (r : Rank) (q : Factor) (xs ys : List (Reading c)) :
    (modern (xs ++ [.proportion (upper r) q] ++ ys)).duration =
      (modern (xs ++ subdivide (c.division r) (.proportion (lower r) q) ++ ys)).duration := by
  simp only [append]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [value,adjacent,mul_left_comm]
  cases c.division r
  · simp [subdivide,parts,value,two_mul]
  simp [subdivide,parts,value,show (3 : Duration) = 2 + 1 from by decide +kernel,
    add_mul,two_mul,add_assoc]

theorem factor_iff (l : Level) (q s : Factor) :
    value (c := c) (.proportion l q) = value (c := c) (.proportion l s) ↔ q = s := by
  constructor
  · intro h
    exact Subtype.ext (mul_right_cancel₀ (positive c l).ne' h)
  rintro rfl
  rfl

def exampleContext : Context := ⟨fun r ↦ if r = .modusMinor then .ternary else .binary,
  NNRat.divNat 1 4,by decide +kernel⟩

def phrase (dot : Bool) : List (Reading exampleContext) :=
  if dot then [.imperfect .modusMinor rfl,.plain .brevis,.plain .brevis,.imperfect .modusMinor rfl]
  else [.plain .longa,.plain .brevis,.altered .modusMinor rfl,.plain .longa]

theorem division_dot : (phrase false).map sign = (phrase true).map sign ∧
    (phrase false).map value = [3,1,2,3] ∧ (phrase true).map value = [2,1,1,2] ∧
    (modern (phrase false)).duration ≠ (modern (phrase true)).duration := by decide +kernel

theorem ratios : unit exampleContext .longa = 6 * unit exampleContext .semibrevis ∧
    value (c := exampleContext) (.proportion .longa ⟨5/6,by decide +kernel⟩) =
      5 * unit exampleContext .semibrevis ∧
    value (c := exampleContext) (.proportion .longa ⟨2/3,by decide +kernel⟩) = 2 := by
  decide +kernel

end Musiclib.Syntax.Mensural
