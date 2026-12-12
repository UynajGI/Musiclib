import Syntax.Styles.Pattern
import Syntax.Counterpoint.Fugue

namespace Musiclib.Syntax.Styles.Pop
open Musiclib.Core Musiclib.Syntax.Fugue

structure Section where
  tune : Subject
  lyrics : List String
  openingLayers : ℕ
  closingLayers : ℕ
  deriving DecidableEq

abbrev Musical (s : Section) := s.tune ≠ [] ∧ ∀ n ∈ s.tune, 0 < n.2

abbrev Hook (motif : Subject) (offset : ℕ) (s : Section) :=
  2 ≤ motif.length ∧ (s.tune.drop offset).take motif.length = motif

abbrev Refrain (a b : Section) := a.tune = b.tune ∧ a.lyrics = b.lyrics

def Prechorus (v p c : Section) :=
  Musical p ∧ p.tune ≠ v.tune ∧ p.tune ≠ c.tune ∧
  v.closingLayers ≤ p.openingLayers ∧ p.openingLayers < p.closingLayers ∧
  p.closingLayers ≤ c.openingLayers

instance (v p c : Section) : Decidable (Prechorus v p c) := by
  unfold Prechorus
  infer_instance

def Bridge (v c b : Section) := Musical b ∧ b.tune ≠ v.tune ∧ b.tune ≠ c.tune

instance (v c b : Section) : Decidable (Bridge v c b) := by
  unfold Bridge
  infer_instance

structure Song where
  verse₁ : Section
  verse₂ : Section
  chorus₁ : Section
  chorus₂ : Section
  pre : Option Section
  bridge : Option Section
  reprise : Section

abbrev VerseChorus (motif : Subject) (offset : ℕ) (s : Song) :=
  Musical s.verse₁ ∧ Musical s.chorus₁ ∧
  s.verse₁.tune = s.verse₂.tune ∧ s.verse₁.lyrics ≠ [] ∧ s.verse₂.lyrics ≠ [] ∧
  s.verse₁.lyrics ≠ s.verse₂.lyrics ∧ s.verse₁.tune ≠ s.chorus₁.tune ∧
  s.chorus₁.lyrics ≠ [] ∧ Hook motif offset s.chorus₁ ∧
  Refrain s.chorus₁ s.chorus₂ ∧ Refrain s.chorus₂ s.reprise ∧
  (∀ p ∈ s.pre.toList, Prechorus s.verse₁ p s.chorus₁ ∧ Prechorus s.verse₂ p s.chorus₂) ∧
  (∀ b ∈ s.bridge.toList, Bridge s.verse₁ s.chorus₁ b)

theorem hook_returns {motif : Subject} {offset : ℕ} {s : Song} (h : VerseChorus motif offset s) :
    Hook motif offset s.chorus₂ ∧ Hook motif offset s.reprise ∧
      s.chorus₁.lyrics = s.reprise.lyrics := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨hlen, hook⟩, ⟨ha, la⟩, ⟨hb, lb⟩, _, _⟩ := h
  exact ⟨⟨hlen, by rw [← ha, hook]⟩, ⟨hlen, by rw [← hb, ← ha, hook]⟩, la.trans lb⟩

private def v : Section := ⟨[(⟨.C, 0, 4⟩, 2), (⟨.D, 0, 4⟩, 2)], ["夜", "深"], 2, 2⟩
private def p : Section := ⟨[(⟨.E, 0, 4⟩, 2), (⟨.F, 0, 4⟩, 2)], ["等", "待"], 2, 4⟩
private def hookTune : Subject := [(⟨.G, 0, 4⟩, 1), (⟨.C, 0, 5⟩, 2)]
private def c : Section := ⟨(⟨.E, 0, 4⟩, 1) :: hookTune, ["天", "亮", "了"], 5, 5⟩
private def b : Section := ⟨[(⟨.A, 0, 3⟩, 4)], ["啊"], 1, 3⟩
private def song : Song := ⟨v, { v with lyrics := ["风", "起"] }, c, c, some p, some b, c⟩

theorem extended_form : VerseChorus hookTune 1 song ∧
    VerseChorus hookTune 1 { song with pre := none, bridge := none } ∧
    ¬ VerseChorus hookTune 0 song ∧ ¬ VerseChorus hookTune 1 { song with verse₂ := v } ∧
    ¬ VerseChorus hookTune 1 { song with bridge := some c } ∧
    ¬ VerseChorus hookTune 1 { song with pre := some { p with closingLayers := 2 } } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

inductive Triad where
  | major (root : PitchClass12)
  | minor (root : PitchClass12)
  deriving DecidableEq

abbrev Axis (home : PitchClass12) (unit : List Triad) :=
  let i := Triad.major home
  let dom := Triad.major (home + 7)
  let vi := Triad.minor (home + 9)
  let iv := Triad.major (home + 5)
  unit = [i, dom, vi, iv] ∨ unit = [vi, iv, i, dom]

abbrev Loop (home : PitchClass12) (copies : ℕ) (unit bars : List Triad) :=
  Axis home unit ∧ Repeats copies unit bars

theorem loop_bars {home : PitchClass12} {copies : ℕ} {unit bars : List Triad}
    (h : Loop home copies unit bars) : bars.length = copies * 4 := by
  rw [repeated_length h.2]
  rcases h.1 with rfl | rfl <;> rfl

private def amFCG : List Triad := [.minor 9, .major 5, .major 0, .major 7]

theorem minor_start : Loop 0 2 amFCG (amFCG ++ amFCG) ∧
    ¬ Loop 0 2 amFCG (amFCG ++ amFCG.reverse) ∧ ¬ Axis 0 (.major 9 :: amFCG.tail) := by
  decide +kernel

end Musiclib.Syntax.Styles.Pop
