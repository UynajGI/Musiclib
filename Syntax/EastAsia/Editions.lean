import Syntax.EastAsia.Opera
import Syntax.EastAsia.Melody
import Syntax.EastAsia.Gagaku
import Syntax.EastAsia.Shakuhachi
import Syntax.EastAsia.Gugak
import Syntax.EastAsia.Sanjo

namespace Musiclib.Syntax.EastAsia
open Musiclib.Core

namespace Opera

def verified (model : List (String × Char)) (shang : ℤ) (suite : List Strain) :
    Option (List ℤ) := do
  guard (matchesSuite model suite && !suite.isEmpty)
  readSuite shang suite

theorem verified_iff (model : List (String × Char)) (shang : ℤ) (xs : List Strain)
    (ps : List ℤ) : verified model shang xs = some ps ↔
    (matchesSuite model xs = true ∧ xs ≠ []) ∧ readSuite shang xs = some ps := by
  cases xs with
  | nil => simp [verified]
  | cons x xs => cases h : matchesSuite model (x :: xs) <;> simp [verified,h]

def evidence (text : List Char) (a : Strain) : Bool :=
  let line := a.initial :: a.continuation
  a.title == "皂羅袍" && text.length == 2 && line.take 2 == text &&
    (Gongche.readLine .kunqu 62 line).isSome

theorem witnesses :
    let broken := openings.map (vary fun _ cs ↦ cs ++ ['?'])
    (verified garden 62 openings).isSome = true ∧ matchesSuite garden broken = true ∧
    verified garden 62 broken = none ∧ verified garden 62 openings.reverse = none ∧
    evidence ['合','四'] ⟨"皂羅袍",'合',['四','上']⟩ = true ∧
    evidence ['工','工'] ⟨"皂羅袍",'合',['四','上']⟩ = false := by decide +kernel

end Opera

namespace Melody
open Musiclib.Global.Chinese

def modalRoute (sections : List (Mode 5 × List PC)) : Bool :=
  decide (2 ≤ sections.length) && sections.all (fun x ↦ cadence x.1 x.2) &&
    (sections.zip sections.tail).all (fun ab ↦ ab.1.1 != ab.2.1 &&
      ab.1.2.getLast? == ab.2.2.head?)

def silkBamboo (m : Mode 5) (a b : List Cell) : Bool :=
  heterophony a b && cadence m (a.map fun c ↦ ((reduce c).1 : PC))

theorem common_tone :
    modalRoute [((2,3),[6,9,11,9]),((2,0),[9,6,4,2])] = true ∧
    modalRoute [((2,3),[6,9,11,9]),((2,0),[11,6,4,2])] = false ∧
    modalRoute [((2,3),[6,9,11,9]),((9,0),[9,11,1,9])] = true := by decide +kernel

theorem decorated_unison :
    let a := [upperGrace (66,3) 1,upperGrace (69,3) 1]
    let b : List Cell := [⟨[(64,1)],(66,2),[]⟩,upperGrace (69,3) 1]
    silkBamboo (2,3) a b = true ∧ silkBamboo (2,0) a b = false := by decide +kernel

end Melody

namespace Gagaku

structure Passage where
  endingMark : Ending
  melody : List PitchClass12

def perform (m : Choshi) (extra : Fin 3) (xs : List Passage) : Bool :=
  etenraku m extra (xs.map Passage.endingMark) && xs.all fun x ↦
    x.melody.getLast? == some x.endingMark.pitch && x.melody.all (scale m).contains

def edition (m n : Choshi) (extra : Fin 3) (xs ys : List Passage) : Bool :=
  perform m extra xs && perform n extra ys && (xs.zip ys).all fun ab ↦
    watashimono m n ab.1.melody == some ab.2.melody

theorem transfer_phrases :
    let original := (sectionPlan .hyojo 0).map fun e ↦ Passage.mk e [4,9,4]
    let target := fun (p : PitchClass12) ↦
      (sectionPlan .oshiki 0).map fun e ↦ Passage.mk e [9,p,9]
    edition .hyojo .oshiki 0 original (target 2) = true ∧
    perform .oshiki 0 (target 4) = true ∧
    edition .hyojo .oshiki 0 original (target 4) = false := by decide +kernel

end Gagaku

namespace Shakuhachi

structure Reading where
  source : String
  target : String
  breath : Breath
  cents : ℤ
  length : Duration

def parallelText (a b : School) (base : SpelledPitch) (xs : List Reading) : Bool :=
  !xs.isEmpty && xs.all fun x ↦ fingering a x.source == some x.breath.holes &&
    translate a b x.source == some x.target && fits base x.breath x.cents && decide (0 < x.length)

theorem different_bends :
    let a : Reading := ⟨"RO","FU",⟨0,false,.neutral⟩,6200,1⟩
    let b : Reading := ⟨"TSU","HO",⟨1,false,.meri⟩,6450,1⟩
    parallelText .tozan .chikuho oneEight [a,b] = true ∧
    parallelText .tozan .chikuho oneEight [a,{ b with cents := 6550 }] = false := by decide +kernel

end Shakuhachi

namespace Sanjo

structure Performance where
  pattern : Jangdan
  beats : Cycle
  mode : Gugak.Mode
  gung : PitchClass12
  notes : List (PitchClass12 × Duration)

def Performance.check (p : Performance) : Bool :=
  fits p.pattern p.beats && p.notes.all (fun x ↦ decide (0 < x.2)) &&
    p.beats.flatten.sum == (p.notes.map Prod.snd).sum &&
    (Gugak.analyze p.mode p.gung (p.notes.map Prod.fst)).isSome &&
    (p.notes.map Prod.fst).getLast? == some p.gung

def schoolVersion (outline : List Part) (sections : List Performance) : Bool :=
  recognized outline && sections.all Performance.check &&
    (outline.flatMap expand).filterMap (fun x ↦ match x with
      | .measured j => some j
      | _ => none) == sections.map Performance.pattern

theorem versions :
    let p := fun j bs ↦ Performance.mk j bs .gyemyeonjo 0 [(3,4),(5,4),(0,4)]
    let first := p .jinyang (List.replicate 4 (List.replicate 6 (NNRat.divNat 1 2)))
    let xs := [first,p .jungmori [List.replicate 12 1],p .jungjungmori fourTriples,
      p .gutgeori fourTriples,p .jajinGutgeori fourTriples,p .jajinmori fourTriples]
    schoolVersion seven xs = true ∧ schoolVersion eight xs = true ∧
    schoolVersion eight ({first with mode := .pyeongjo} :: xs.tail) = false := by decide +kernel

def origins (parts : List Part) : List (ℕ × Part) :=
  parts.zipIdx.flatMap fun p ↦ (expand p.1).map fun item ↦ (p.2,item)

theorem origins_iff (parts : List Part) (i : ℕ) (q : Part) :
    (i, q) ∈ origins parts ↔ ∃ p, parts[i]? = some p ∧ q ∈ expand p := by
  simp only [origins, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_map]
  constructor
  · rintro ⟨⟨p, j⟩, hp, t, ht, he⟩
    cases he
    exact ⟨p, hp, ht⟩
  · rintro ⟨p, hp, hq⟩
    exact ⟨(p, i), hp, q, hq, rfl⟩

theorem origins_expand (parts : List Part) :
    (origins parts).map Prod.snd = parts.flatMap expand := by
  have h : parts.zipIdx.map Prod.fst = parts := by
    apply List.ext_getElem <;> simp
  calc
    _ = (parts.zipIdx.map Prod.fst).flatMap expand := by
      rw [List.flatMap_map]
      simp [origins, List.map_flatMap, Function.comp_def]
    _ = _ := by rw [h]

theorem compare_outlines : (origins seven).map Prod.snd = (origins eight).map Prod.snd ∧
    (origins seven).map Prod.fst = [0,1,2,3,4,4,5,6] ∧
    (origins eight).map Prod.fst = [0,1,2,3,4,5,6,7] ∧
    (origins seven).map Prod.snd ≠ (origins (eight.eraseIdx 5)).map Prod.snd := by
  decide +kernel

end Sanjo

namespace Shakuhachi

def alignment (a b : School) (xs ys : List String) :=
  (List.range (max xs.length ys.length)).map fun i ↦
    (i, xs[i]?, ys[i]?, (xs[i]?.bind fun s ↦ translate a b s).isSome &&
      (xs[i]?.bind fun s ↦ translate a b s) == ys[i]?)

private theorem signs_iff (a b : School) (x y : Option String) :
    ((x.bind (translate a b)).isSome && (x.bind (translate a b)) == y) = true ↔
      ∃ i, x = some (syllable a i) ∧ y = some (syllable b i) := by
  constructor
  · intro h
    cases x with
    | none => simp at h
    | some s =>
      cases hf : fingering a s with
      | none => simp [translate, hf] at h
      | some i =>
        unfold fingering at hf
        have hs := List.find?_some hf
        simp only [decide_eq_true_eq] at hs
        subst s
        simp [translate_reading] at h
        exact ⟨i, rfl, h.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    simp [translate_reading]

theorem alignment_iff (a b : School) (xs ys : List String) :
    (alignment a b xs ys).all (fun row ↦ row.2.2.2) = true ↔
      ∃ holes : List OpenHoles, xs = holes.map (syllable a) ∧ ys = holes.map (syllable b) := by
  simp only [alignment, List.all_map, List.all_eq_true, Function.comp_apply, List.mem_range,
    signs_iff]
  constructor
  · intro h
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons y ys => obtain ⟨_, he, _⟩ := h 0 (by simp); simp at he
    | cons x xs ih =>
      cases ys with
      | nil => obtain ⟨_, _, he⟩ := h 0 (by simp); simp at he
      | cons y ys =>
        obtain ⟨i, hx, hy⟩ := h 0 (by simp)
        obtain ⟨is, hxs, hys⟩ := ih ys fun n hn ↦ by
          simpa using h (n + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
        exact ⟨i :: is, by simp [hx, hxs], by simp [hy, hys]⟩
  · rintro ⟨hs, rfl, rfl⟩ i hi
    simp only [List.length_map, max_self] at hi
    exact ⟨hs[i], by simp [hi], by simp [hi]⟩

theorem aligned_signs :
    alignment .tozan .chikuho ["RO","TSU"] ["FU","HO"] =
      [(0,some "RO",some "FU",true),(1,some "TSU",some "HO",true)] ∧
    alignment .tozan .chikuho ["RO","TSU"] ["FU"] =
      [(0,some "RO",some "FU",true),(1,some "TSU",none,false)] ∧
    alignment .tozan .chikuho ["RO"] ["HO"] = [(0,some "RO",some "HO",false)] := by
  decide +kernel

end Shakuhachi
end Musiclib.Syntax.EastAsia
