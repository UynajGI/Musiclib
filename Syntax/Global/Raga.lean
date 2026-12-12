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
