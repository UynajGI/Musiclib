import Syntax.TonalReduction
import Syntax.BachSATB

namespace Musiclib.Syntax.Analysis.Hierarchy
open Musiclib.Core Musiclib.Syntax.Schenker

inductive Line where
  | third | fifth | octave
  deriving DecidableEq

def Line.size : Line → ℕ
  | .third => 3
  | .fifth => 5
  | .octave => 8

def degrees (k : Key) (l : Line) : List SpelledPitch :=
  let third := [Interval.applyTo ⟨9, 12 + Functional.chordThird k.mode .tonic⟩ k.tonic,
    Interval.applyTo ⟨8, 14⟩ k.tonic, Interval.applyTo ⟨7, 12⟩ k.tonic]
  let fifth := Interval.applyTo ⟨11, 19⟩ k.tonic :: Interval.applyTo ⟨10, 17⟩ k.tonic :: third
  match l with
  | .third => third
  | .fifth => fifth
  | .octave => Interval.applyTo ⟨14, 24⟩ k.tonic ::
      Interval.applyTo ⟨13, if k.mode = .major then 23 else 22⟩ k.tonic ::
      Interval.applyTo ⟨12, if k.mode = .major then 21 else 20⟩ k.tonic :: fifth

theorem degrees_length (k : Key) (l : Line) : (degrees k l).length = l.size := by
  cases l <;> rfl

abbrev BassLine (k : Key) (ps : List SpelledPitch) : Prop :=
  ps = [k.tonic, Interval.applyTo ⟨4, 7⟩ k.tonic, k.tonic] ∨
  ps = [k.tonic, Interval.applyTo ⟨-3, -5⟩ k.tonic, k.tonic]

def anchors {α : Type} (l : Line) (xs : List α) : List α :=
  match l with
  | .third => xs
  | .fifth => xs.take 1 ++ xs.drop 3
  | .octave => xs.take 1 ++ xs.drop 6

theorem three_anchors {α : Type} (l : Line) {xs : List α} (h : xs.length = l.size) :
    (anchors l xs).length = 3 := by
  cases l <;> simp [anchors, h, Line.size]

theorem compose {a b c : IndexedMelody} (hab : IndexedReduces a b)
    (hbc : IndexedReduces b c) : IndexedReduces a c := by
  induction hab with
  | refl => exact hbc
  | cons step _ ih => exact .cons step (ih hbc)

theorem retained_events {a b : IndexedMelody} (h : IndexedReduces a b) :
    b.surface.Sublist a.surface := by
  induction h with
  | refl => exact .refl _
  | cons st _ ih => exact ih.trans st.sublist

theorem retained_head {a b : IndexedMelody} (h : IndexedReduces a b) : a.head = b.head := by
  have one {x y : IndexedMelody} (st : IndexedStep x y) : x.head = y.head := by
    induction st with
    | repetition s _ | neighbor s _ _ | passing s _ | arpeggiation s _ => cases s <;> rfl
    | left s _ _ ih | right s _ _ ih => cases s <;> simp [MusicTree.head, ih]
  induction h with
  | refl => rfl
  | cons st _ ih => exact (one st).trans ih

inductive Layers : IndexedMelody → List IndexedMelody → IndexedMelody → Prop where
  | finish {a b} : IndexedReduces a b → Layers a [] b
  | via {a b c rest} : IndexedReduces a b → Layers b rest c → Layers a (b :: rest) c

theorem Layers.collapse {a b ms} (h : Layers a ms b) : IndexedReduces a b := by
  induction h with
  | finish st => exact st
  | via st _ ih => exact compose st ih

theorem Layers.factor {a b ms} (h : Layers a ms b) {m : IndexedMelody} (hm : m ∈ ms) :
    IndexedReduces a m ∧ IndexedReduces m b := by
  induction h with
  | finish => cases hm
  | via st tail ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨st, tail.collapse⟩
    · exact ⟨compose st (ih hm).1, (ih hm).2⟩

structure Reading (v : Voice) where
  foreground : IndexedMelody
  middle : List IndexedMelody
  background : IndexedMelody
  source : foreground.surface = references v
  stages : Layers foreground middle background

def Reading.indices {v : Voice} (h : Reading v) := h.background.surface.map NoteRef.index

theorem Reading.intermediate {v : Voice} (h : Reading v) {m : IndexedMelody}
    (hm : m ∈ h.middle) : m.surface.Sublist (references v) ∧
      h.background.surface.Sublist m.surface ∧ m.head = h.background.head := by
  obtain ⟨upper, lower⟩ := h.stages.factor hm
  rw [← h.source]
  exact ⟨retained_events upper, retained_events lower, retained_head lower⟩

theorem step_endpoints {a b : Melody} (h : Step a b) :
    a.surface.head? = b.surface.head? ∧ a.surface.getLast? = b.surface.getLast? := by
  induction h with
  | repetition | neighbor | passing | arpeggiation => constructor <;> rfl
  | left _ _ _ ih | right _ _ _ ih =>
    constructor
    · simp only [MusicTree.surface, List.head?_append, ih.1]
    · simp only [MusicTree.surface, List.getLast?_append, ih.2]

theorem reduction_endpoints {a b : Melody} (h : Reduces a b) :
    a.surface.head? = b.surface.head? ∧ a.surface.getLast? = b.surface.getLast? := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | cons st _ ih =>
    have ends := step_endpoints st
    exact ⟨ends.1.trans ih.1, ends.2.trans ih.2⟩

theorem Reading.endpoints {v : Voice} (r : Reading v) :
    ((references v).map NoteRef.pitch).head? = (erase r.background).surface.head? ∧
    ((references v).map NoteRef.pitch).getLast? = (erase r.background).surface.getLast? := by
  have h := reduction_endpoints r.stages.collapse.erase_steps
  rwa [erase_surface r.foreground, r.source] at h

def ofVoice {v : Voice} {m : Melody} (h : VoiceReduction v m) : Reading v :=
  ⟨h.foreground, [], h.retained, h.source, .finish h.steps⟩

structure Fundamental (k : Key) (l : Line) (b u : Voice) where
  bass : Reading b
  upper : Reading u
  descent : (erase upper.background).surface = degrees k l
  support : BassLine k (erase bass.background).surface
  aligned : (bass.indices.zip (anchors l upper.indices)).Sublist (alignedIndices b u)

def fromUrsatz {s : Score} {k : Key} {base : Ursatz k} (h : ScoreReduction s base) :
    Fundamental k .third h.bassVoice h.upperVoice where
  bass := ofVoice h.bass
  upper := ofVoice h.upper
  descent := (congrArg MusicTree.surface h.upper.target).trans base.urlinie
  support := by
    change BassLine k (erase h.bass.retained).surface
    rw [h.bass.target]
    exact base.bassbrechung
  aligned := h.simultaneous

theorem Fundamental.locate {k l b u} (h : Fundamental k l b u) {i j : ℕ}
    (hit : (i, j) ∈ h.bass.indices.zip (anchors l h.upper.indices)) :
    ∃ s ∈ (CounterpointInput.ofVoices b u).slices, s.cf.index = i ∧ s.cp.index = j := by
  have actual := h.aligned.subset hit
  unfold alignedIndices at actual
  obtain ⟨s, hs, eq⟩ := List.mem_map.mp actual
  exact ⟨s, hs, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

theorem Fundamental.contacts {k l b u} (h : Fundamental k l b u) :
    (h.bass.indices.zip (anchors l h.upper.indices)).length = 3 := by
  have hu : h.upper.indices.length = l.size := by
    have he := congrArg List.length h.descent
    simpa [Reading.indices, degrees_length] using he
  have hb : h.bass.indices.length = 3 := by
    rcases h.support with eq | eq <;>
      simpa [Reading.indices] using congrArg List.length eq
  simp [hb, three_anchors l hu]

namespace Example

private def c : SpelledPitch := ⟨.C, 0, 3⟩
private def g : SpelledPitch := ⟨.G, 0, 3⟩
private def c4 : SpelledPitch := ⟨.C, 0, 4⟩
private def d4 : SpelledPitch := ⟨.D, 0, 4⟩
private def e4 : SpelledPitch := ⟨.E, 0, 4⟩
private def f4 : SpelledPitch := ⟨.F, 0, 4⟩
private def g4 : SpelledPitch := ⟨.G, 0, 4⟩
private def a4 : SpelledPitch := ⟨.A, 0, 4⟩

def bass : Voice := ⟨[.note c 6, .note g 1, .note c 1]⟩
def melody : Voice := ⟨[g4, a4, g4, f4, f4, e4, d4, c4].map fun p ↦ .note p 1⟩

private def bassTree : IndexedMelody := span .right ⟨0, c⟩ ⟨1, g⟩ ⟨2, c⟩
private def ending : IndexedMelody := span .right ⟨5, e4⟩ ⟨6, d4⟩ ⟨7, c4⟩
private def repeated : IndexedMelody := .join .left (.event ⟨3, f4⟩) (.event ⟨4, f4⟩)
private def turn : IndexedMelody := span .left ⟨0, g4⟩ ⟨1, a4⟩ ⟨2, g4⟩

def upper : Reading melody where
  foreground := .join .right turn (.join .right repeated ending)
  middle := [.join .right (.event ⟨0, g4⟩) (.join .right repeated ending)]
  background := .join .right (.event ⟨0, g4⟩) (.join .right (.event ⟨3, f4⟩) ending)
  source := rfl
  stages := .via (.cons (.left .right _ (.neighbor .left rfl (by decide))) (.refl _))
    (.finish (.cons (.right .right _ (.left .right _ (.repetition .left rfl))) (.refl _)))

def fifth : Fundamental ⟨c, .major⟩ .fifth bass melody where
  bass := ⟨bassTree, [], bassTree, rfl, .finish (.refl _)⟩
  upper := upper
  descent := rfl
  support := Or.inl rfl
  aligned := by decide +kernel

theorem middle_retains_both_F : (upper.middle.map MusicTree.surface).map
    (List.map NoteRef.index) = [[0, 3, 4, 5, 6, 7]] := rfl

def late : Voice := ⟨[.note c 7, .note g (NNRat.divNat 1 2), .note c (NNRat.divNat 1 2)]⟩

theorem disjoint_dominant : references bass = references late ∧
    ¬ (fifth.bass.indices.zip (anchors .fifth upper.indices)).Sublist
      (alignedIndices late melody) := by decide +kernel

theorem descending_minor : degrees ⟨c, .minor⟩ .octave =
    [⟨.C, 0, 5⟩, ⟨.B, -1, 4⟩, ⟨.A, -1, 4⟩, g4, f4, ⟨.E, -1, 4⟩, d4, c4] ∧
    degrees ⟨c, .minor⟩ .octave ≠
      [⟨.C, 0, 5⟩, ⟨.B, 0, 4⟩, ⟨.A, -1, 4⟩, g4, f4, ⟨.E, -1, 4⟩, d4, c4] := by decide

open Musiclib.Syntax.Schenker.SATB.R278 in
theorem bach_outer_voices :
    [f0, f3, f5].map (fun f ↦ (f.part 0).pitch) = degrees ⟨⟨.E, 0, 3⟩, .major⟩ .third ∧
    BassLine ⟨⟨.E, 0, 3⟩, .major⟩ ([f0, f3, f5].map fun f ↦ (f.part 3).pitch) ∧
    ∀ f ∈ [f0, f3, f5], SATB.Sync score f := by decide +kernel

end Example
end Musiclib.Syntax.Analysis.Hierarchy
