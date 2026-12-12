import Math.Global.Maqam
import Mathlib.Data.Fin.VecNotation

/-! # Sayr 转调路径

边必须在曲式规则中获准，且枢纽音同时属于两端的 Maqam。
-/

namespace Musiclib.Syntax.Global.Sayr
open Musiclib.Global.Maqam

structure RuleSet (g : Grid) (n : ℕ) where
  mode : Fin n → Mode g
  edges : List (Fin n × Fin n)

variable {g : Grid} {n : ℕ}

def walk (R : RuleSet g n) (goal : Fin n) : Fin n → List (PC g × Fin n) → Bool
  | here, [] => decide (here = goal)
  | here, (pivot,next)::rest => decide ((here,next) ∈ R.edges ∧
      pivot ∈ (R.mode here).scale ∧ pivot ∈ (R.mode next).scale) && walk R goal next rest

theorem shared_pivot {R : RuleSet g n} {goal here next : Fin n} {p : PC g} {rest}
    (h : walk R goal here ((p,next)::rest) = true) :
    p ∈ (R.mode here).scale ∩ (R.mode next).scale := by
  simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Finset.mem_inter.mpr h.1.2

def route24 : RuleSet .quarter 3 := ⟨![rast24,bayati24,overlap24],[(0,1),(1,2),(2,0)]⟩
def route53 : RuleSet .comma 2 := ⟨![rast53,hijaz53],[(0,1),(1,0)]⟩

theorem walk_examples : walk route24 2 0 [(14,1),(10,2)] = true ∧
    walk route24 2 0 [(10,2)] = false ∧ walk route24 1 0 [(7,1)] = false ∧
    walk route53 0 0 [(31,1),(22,0)] = true := by decide +kernel

end Musiclib.Syntax.Global.Sayr
