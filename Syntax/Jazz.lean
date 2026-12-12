import Math.SetTheory.Basic

/-! # 属七和弦的导音、巨步循环及配音检查 -/

namespace Musiclib.Syntax.Jazz
open Musiclib.Core Musiclib.Math.SetTheory

abbrev PC := PitchClass12

def dominant (r : PC) : PcSet := {r, r+4, r+7, r+10}
def guide (r : PC) : PcSet := {r+4, r+10}

theorem tritone_substitution : ∀ r : PC,
    guide r = guide (r+6) ∧ r+4 = r+6+10 ∧ r+10 = r+6+4 ∧
    dominant r ∩ dominant (r+6) = guide r := by decide +kernel

/-- 大三度循环是三阶子群的陪集。-/
def thirds : ZMod 3 →+ PC where
  toFun i := 4 * (i.val : PC)
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

def center (tonic : PC) (step : ZMod 3) := tonic - thirds step

theorem coltrane_cycle : ∀ tonic : PC, ∀ i j : ZMod 3,
    (center tonic i = center tonic j ↔ i = j) ∧
    center tonic (i+1) + 4 = center tonic i ∧ center tonic (i+3) = center tonic i := by
  decide +kernel

inductive Quality where
  | minor7 | dominant7 | major7
  deriving DecidableEq, Repr

structure Chord where
  root : PC
  quality : Quality
  deriving DecidableEq

/-- 每个中心展开为局部的 ii–V–I。-/
def bridge (r : PC) : List Chord :=
  [⟨r+2,.minor7⟩,⟨r+7,.dominant7⟩,⟨r,.major7⟩]

def giantSteps (r : PC) : List Chord :=
  ([0,1,2] : List (ZMod 3)).flatMap fun i ↦ bridge (center r i)

theorem bridge_resolution : ∀ r : PC, ∀ i : Fin 3,
    (giantSteps r)[3*i.val+2]? = some ⟨center r i,.major7⟩ := by decide +kernel

def third : Quality → PC | .minor7 => 3 | _ => 4
def seventh : Quality → PC | .major7 => 11 | _ => 10

structure JazzVoicingRuleSet where
  scale : Quality → PcSet
  avoid : Quality → PcSet
  requireRoot : Bool
  requireFifth : Bool
  maxSpan : ℕ

/-- 和弦音阶用相对根音的半音数表示。各声部严格从低到高，避免音优先排除。-/
def accepts (R : JazzVoicingRuleSet) (c : Chord) (notes : List ℕ) : Bool :=
  let pcs := notes.map fun p ↦ (p : PC) - c.root
  let q := c.quality
  decide (notes.Pairwise (· < ·)) && notes.all (fun p ↦ decide (p ≤ 127)) &&
    decide (third q ∈ pcs ∧ seventh q ∈ pcs) &&
    (!R.requireRoot || decide (0 ∈ pcs)) && (!R.requireFifth || decide (7 ∈ pcs)) &&
    pcs.all (fun p ↦ decide (p ∈ R.scale q ∧ p ∉ R.avoid q)) &&
    decide (notes.getLast?.getD 0 - notes.head?.getD 0 ≤ R.maxSpan)

def shell : JazzVoicingRuleSet where
  scale
    | .minor7 => {0,2,3,5,7,9,10}
    | .dominant7 => {0,2,4,5,7,9,10}
    | .major7 => {0,2,4,5,7,9,11}
  avoid | .minor7 => ∅ | _ => {5}
  requireRoot := false
  requireFifth := false
  maxSpan := 16

theorem rootless_shell : accepts shell ⟨7,.dominant7⟩ [59,65] = true ∧
    accepts shell ⟨7,.dominant7⟩ [59,60,65] = false ∧
    accepts shell ⟨7,.dominant7⟩ [55,59,62] = false := by decide +kernel

end Musiclib.Syntax.Jazz
