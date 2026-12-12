import Syntax.Phrase.Classical

namespace Musiclib.Syntax.Phrase.Form
open Musiclib.Core

structure Section where
  startKey : SpelledPitch
  endKey : SpelledPitch
  themeLength : ℕ
  music : Passage

def sameKey (a b : SpelledPitch) : Bool := relative a b == (0,0)

def Section.theme (s : Section) : Voice := window s.music.upper 0 s.themeLength

def Section.valid (s : Section) : Bool :=
  decide (2 ≤ s.themeLength ∧ s.themeLength ≤ s.music.upper.events.length) &&
    s.music.opens s.startKey && s.music.cadence? s.endKey == some Cadence.perfect

def Section.closed (s : Section) : Bool := s.valid && sameKey s.startKey s.endKey

def connects (a b : Section) (bridge : Option Passage) : Bool :=
  match bridge with
  | none => sameKey a.endKey b.startKey
  | some p => p.opens a.endKey && p.cadence? b.startKey == some Cadence.half

def returnOf (a reprise : Section) : Bool :=
  reprise.closed && sameKey a.startKey reprise.startKey && sameMotive a.theme reprise.theme

def episode (a b : Section) : Bool := b.closed && !sameMotive a.theme b.theme

def continuousBinary (a b : Section) : Bool :=
  a.valid && b.valid && relative a.startKey a.endKey == (4,7) && connects a b none &&
    sameKey a.startKey b.endKey

structure Ternary where
  opening : Section
  middle : Section
  reprise : Section
  transition : Option Passage
  retransition : Option Passage

def Ternary.valid (f : Ternary) : Bool :=
  f.opening.closed && episode f.opening f.middle && returnOf f.opening f.reprise &&
    connects f.opening f.middle f.transition && connects f.middle f.reprise f.retransition

structure Rondo where
  firstCycle : Ternary
  secondEpisode : Section
  lastRefrain : Section
  transition : Option Passage
  retransition : Option Passage

def Rondo.valid (f : Rondo) : Bool :=
  f.firstCycle.valid && episode f.firstCycle.opening f.secondEpisode &&
    !sameMotive f.firstCycle.middle.theme f.secondEpisode.theme &&
    connects f.firstCycle.reprise f.secondEpisode f.transition &&
    connects f.secondEpisode f.lastRefrain f.retransition &&
    returnOf f.firstCycle.opening f.lastRefrain

theorem return_contour {a b : Section} (h : returnOf a b = true) :
    contour a.theme = contour b.theme := by
  simp only [returnOf, sameMotive, Bool.and_eq_true, beq_iff_eq] at h
  exact congrArg (fun xs : List Interval ↦ xs.map fun i ↦ i.chromatic.sign) h.2.1.2

theorem Rondo.refrains (f : Rondo) (h : f.valid = true) :
    contour f.firstCycle.opening.theme = contour f.firstCycle.reprise.theme ∧
    contour f.firstCycle.opening.theme = contour f.lastRefrain.theme := by
  simp only [Rondo.valid, Ternary.valid, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, h₁, _, _, _, _, _, _, h₂⟩ := h
  exact ⟨return_contour h₁, return_contour h₂⟩

def variationOf (theme variant : Section) : Bool :=
  variant.closed && sameKey theme.startKey variant.startKey &&
    theme.music.bass == variant.music.bass && variationStep theme.theme variant.theme

def variations (theme : Section) (variants : List Section) : Bool :=
  theme.closed && decide (2 ≤ variants.length) && variants.all (variationOf theme) &&
    (variants.map fun s ↦ s.music.upper).eraseDups.length == variants.length

theorem variations_bass {theme s : Section} {variants : List Section}
    (h : variations theme variants = true) (hs : s ∈ variants) :
    theme.music.bass = s.music.bass := by
  simp only [variations, Bool.and_eq_true, List.all_eq_true] at h
  have hv := h.1.2 s hs
  simp only [variationOf, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.2

section
private def c : SpelledPitch := ⟨.C,0,4⟩
private def f : SpelledPitch := ⟨.F,0,4⟩
private def g : SpelledPitch := ⟨.G,0,4⟩
private def line (oct : ℤ) (xs : List Letter) : Voice :=
  ⟨xs.map fun x ↦ .note ⟨x,0,oct⟩ 1⟩
private def bars (upper bass : List Letter) : Passage := ⟨line 4 upper, line 3 bass⟩
private def opening (u : Letter) : Section :=
  ⟨c,c,2,bars [.C,u,.D,.C] [.C,.C,.G,.C]⟩
private def away : Section := ⟨g,g,2,bars [.B,.G,.A,.G] [.G,.G,.D,.G]⟩
private def other : Section := ⟨f,f,2,bars [.F,.C,.G,.F] [.F,.F,.C,.F]⟩
private def outward : Section := ⟨c,g,2,bars [.C,.E,.A,.G] [.C,.C,.D,.G]⟩
private def inward : Section := ⟨g,c,2,bars [.B,.G,.D,.C] [.G,.G,.G,.C]⟩
private def aba : Ternary := ⟨opening .E, away, opening .E,
  some (bars [.C,.A] [.C,.D]), some (bars [.G,.F,.D] [.G,.F,.G])⟩
private def abaca : Rondo := ⟨aba,other,opening .E,
  some (bars [.C,.F,.G] [.C,.F,.C]), some (bars [.F,.D] [.F,.G])⟩

example : continuousBinary outward inward = true ∧ continuousBinary outward away = false := by
  decide +kernel
example : aba.valid = true ∧ Ternary.valid { aba with retransition := none } = false := by
  decide +kernel
example : abaca.valid = true ∧ Rondo.valid { abaca with lastRefrain := opening .G } = false := by
  decide +kernel
example : variations (opening .E) [opening .D,opening .G] = true ∧
    variations (opening .E) [opening .G,opening .G] = false := by decide +kernel
end

end Musiclib.Syntax.Phrase.Form
