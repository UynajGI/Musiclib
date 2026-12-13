import Math.Global.Indian

/-! # 用有向步进与特征乐汇检查拉格乐句

第 22 号位置表示上方八度主音，其余位置取自 22 śruti 音高表。
示例刻意在下行中加入上行跳过的音级，展示方向约束。
-/

namespace Musiclib.Syntax.Global.Raga
open Musiclib.Global.Indian

abbrev Degree := Fin 23

def frequency (i : Degree) : ℚ := if h : i.val < 22 then ratio ⟨i.val,h⟩ else 2

structure RuleSet where
  aroha : List Degree
  avaroha : List Degree
  vadi : Degree
  samvadi : Degree
  pakad : List Degree
  valid : aroha.Pairwise (· < ·) ∧ avaroha.Pairwise (· > ·) ∧
    aroha.head? = some 0 ∧ avaroha.getLast? = some 0 ∧
    aroha.getLast? = some 22 ∧ avaroha.head? = some 22 ∧
    vadi ≠ samvadi ∧ vadi ∈ aroha ∧ samvadi ∈ avaroha ∧ 2 ≤ pakad.length

def pairs (s : List Degree) := s.zip s.tail

def legal (R : RuleSet) (s : List Degree) : Bool :=
  (pairs s).all fun e ↦ decide (e ∈ pairs R.aroha ∨ e ∈ pairs R.avaroha)

def accepts (R : RuleSet) (s : List Degree) : Bool :=
  legal R s && decide (R.vadi ∈ s ∧ R.samvadi ∈ s) && s.tails.any (R.pakad.isPrefixOf ·)

theorem path_sound {R : RuleSet} {s : List Degree} (h : accepts R s = true) :
    ∀ e ∈ pairs s, e ∈ pairs R.aroha ∨ e ∈ pairs R.avaroha := by
  simp only [accepts, Bool.and_eq_true, legal, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

inductive Direction where | rising | falling | turn deriving DecidableEq

structure RouteState where
  last : Option Degree
  direction : Direction
  hasVadi : Bool
  hasSamvadi : Bool
  matched : Bool
  recent : List Degree

def transition (R : RuleSet) (s : RouteState) (x : Degree) : Option RouteState :=
  let edgeOK := match s.last with
    | none => decide (x = 0)
    | some y => decide ((y,x) ∈ pairs R.aroha ∨ (y,x) ∈ pairs R.avaroha ∨
        (y = x ∧ x = R.vadi))
  let recent := s.recent ++ [x]
  if edgeOK then some {
    last := some x
    direction := match s.last with
      | none => .rising
      | some y => if y < x then .rising else if x < y then .falling else .turn
    hasVadi := s.hasVadi || decide (x = R.vadi)
    hasSamvadi := s.hasSamvadi || decide (x = R.samvadi)
    matched := s.matched || decide (R.pakad.isSuffixOf recent)
    recent := recent.drop (recent.length - R.pakad.length)
  } else none

def route (R : RuleSet) : RouteState → List Degree → Bool
  | s, [] => decide (s.last = some 22) && s.hasVadi && s.hasSamvadi && s.matched
  | s, x :: xs => (transition R s x).any fun t ↦ route R t xs

def initial : RouteState := ⟨none,.rising,false,false,false,[]⟩

inductive Walk (R : RuleSet) : RouteState → List Degree → Prop where
  | done {s} : s.last = some 22 → s.hasVadi = true → s.hasSamvadi = true →
      s.matched = true → Walk R s []
  | step {s t x xs} : transition R s x = some t → Walk R t xs → Walk R s (x :: xs)

theorem route_iff (R : RuleSet) (s : RouteState) (xs : List Degree) :
    route R s xs = true ↔ Walk R s xs := by
  induction xs generalizing s with
  | nil =>
    simp only [route, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩; exact .done h1 h2 h3 h4
    · intro h; cases h with | done h1 h2 h3 h4 => exact ⟨h1,h2,h3,h4⟩
  | cons x xs ih =>
    constructor
    · intro h
      cases e : transition R s x with
      | none => simp [route, e] at h
      | some t =>
        exact .step e ((ih t).mp (by simpa [route, e] using h))
    · intro h
      cases h with
      | @step s t x xs e p =>
        simp [route, e, (ih t).mpr p]

def exampleRule : RuleSet :=
  ⟨[0,4,7,13,16,22],[22,16,13,9,7,4,0],7,13,[7,13,9,7],by decide⟩

/-- Bhimpalasi 简化骨架，取 Sa g ma Pa n Sa 与 Sa n Dha Pa ma g Re Sa。
`gmPnDP` 转折用 n→D，音级到纯律格点的对应为本例选择。-/
def bhimpalasi : RuleSet :=
  ⟨[0,6,9,13,18,22],[22,18,16,13,9,6,4,0],9,0,[6,9,13,18,16,13],by decide⟩

theorem bhimpalasi_phrase :
    (18,16) ∈ pairs bhimpalasi.avaroha ∧ (18,16) ∈ pairs bhimpalasi.pakad ∧
    accepts bhimpalasi [0,6,9,13,18,16,13,9,6,4,0] = true ∧
    legal bhimpalasi [0,4,6] = false ∧ legal bhimpalasi [6,4,0] = true ∧
    accepts bhimpalasi [0,6,9,13,18,22] = false := by decide +kernel

theorem asymmetry : accepts exampleRule [0,4,7,13,9,7,4,0] = true ∧
    legal exampleRule [7,9,13] = false ∧ legal exampleRule [13,9,7] = true ∧
    accepts exampleRule [0,4,7,13,16,22] = false := by decide +kernel

end Musiclib.Syntax.Global.Raga
