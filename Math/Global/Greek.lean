import Math.Tuning.Basic

namespace Musiclib.Global.Greek
open Musiclib.Math.Tuning

structure Division where
  low : Ratio
  middle : Ratio
  high : Ratio
  rising : 1 < low.val ∧ 1 < middle.val ∧ 1 < high.val
  deriving DecidableEq

def steps (d : Division) := [d.low,d.middle,d.high]

def width (d : Division) := (steps d).prod

def tone : Ratio := ⟨9/8,by norm_num⟩
def limma : Ratio := ⟨256/243,by norm_num⟩
def fourth : Ratio := ⟨4/3,by norm_num⟩

inductive Join where
  | conjunct | disjunct
  deriving DecidableEq

def bridge : Join → List Ratio
  | .conjunct => []
  | .disjunct => [tone]

def extend : List (Join × Division) → List Ratio
  | [] => []
  | (j,d) :: ds => bridge j ++ steps d ++ extend ds

theorem span (d : Division) (ds : List (Join × Division)) :
    (steps d ++ extend ds).prod = width d * (ds.map fun a ↦ width a.2).prod *
      tone ^ (ds.map Prod.fst).count .disjunct := by
  have aux (xs : List (Join × Division)) : (extend xs).prod =
      (xs.map fun a ↦ width a.2).prod * tone ^ (xs.map Prod.fst).count .disjunct := by
    induction xs with
    | nil => simp [extend]
    | cons x xs ih =>
      obtain ⟨j,a⟩ := x
      cases j <;> simp [extend,bridge,ih,width,pow_succ] <;> ac_rfl
  rw [List.prod_append,aux,← mul_assoc]
  rfl

def first : Division := ⟨limma,tone,tone,by decide +kernel⟩
def second : Division := ⟨tone,limma,tone,by decide +kernel⟩
def third : Division := ⟨tone,tone,limma,by decide +kernel⟩

theorem divisions (d : Division) :
    (width d = fourth ∧ ∀ r ∈ steps d, r = tone ∨ r = limma) ↔
      d = first ∨ d = second ∨ d = third := by
  constructor
  · obtain ⟨l,m,h,_⟩ := d
    rintro ⟨hw,hs⟩
    have a := hs l (by simp [steps])
    have b := hs m (by simp [steps])
    have c := hs h (by simp [steps])
    simp only [width,steps,List.prod_cons,List.prod_nil,mul_one] at hw
    have eq : l.val * (m.val * h.val) = 4/3 := congrArg (fun q : Ratio ↦ q.val) hw
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
      norm_num [tone,limma] at eq
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  rintro (rfl | rfl | rfl) <;> constructor
  all_goals first | decide +kernel | simp [steps,first,second,third]

theorem distinct : first ≠ second ∧ first ≠ third ∧ second ≠ third := by decide +kernel

theorem pair (a b : Division) (ha : width a = fourth) (hb : width b = fourth) :
    (steps a ++ extend [(.conjunct,b)]).prod.val = 16/9 ∧
    (steps a ++ extend [(.disjunct,b)]).prod.val = 2 := by
  rw [span,span,ha]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,hb]
  decide +kernel

end Musiclib.Global.Greek
