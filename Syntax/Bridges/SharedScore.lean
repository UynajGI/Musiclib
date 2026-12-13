import Syntax.Bridges.Readings
import Syntax.Analysis.Reduction
import Syntax.Analysis.Semiotics
import Syntax.Instruments.Fingerings
import Math.Expectation.Inference
import Math.Sound.Identification
import Math.Topos.CoordinationImage

noncomputable section
namespace Musiclib.Syntax.Bridges.SharedScore
open Musiclib.Core Musiclib.Cognition.InfoTheory Musiclib.Expectation.Inference
open scoped Classical

variable {X Y Z : Type*} [Fintype X]

def imageLaw (p : Distribution X) (q : X → Y) : Distribution (Set.range q) :=
  p.push (Set.rangeFactorization q)

theorem image_mass (p : Distribution X) (q : X → Y) (x : X) :
    (imageLaw p q).prob (Set.rangeFactorization q x) =
      ∑ i, if q i = q x then p.prob i else 0 := by
  simp [imageLaw, Distribution.push, Set.rangeFactorization, Subtype.mk.injEq]

theorem project (p : Distribution X) (q : X → Y) :
    (∑ y, (imageLaw p q).prob y) = 1 ∧
    entropy p - entropy (imageLaw p q) = conditionalEntropy p (Set.rangeFactorization q) ∧
    (conditionalEntropy p (Set.rangeFactorization q) = 0 ↔
      ∀ x y, 0 < p.prob x → 0 < p.prob y → q x = q y → x = y) := by
  refine ⟨(imageLaw p q).total, sub_eq_iff_eq_add.mpr ?_, ?_⟩
  · rw [add_comm]
    exact entropy_chain p _
  · simp only [lossless_iff, Set.rangeFactorization, Subtype.mk.injEq]

def SameFibres (q : X → Y) (r : X → Z) := ∀ i j, q i = q j ↔ r i = r j

theorem same_mass {q : X → Y} {r : X → Z} (h : SameFibres q r)
    (p : Distribution X) (x : X) :
    (imageLaw p q).prob (Set.rangeFactorization q x) =
      (imageLaw p r).prob (Set.rangeFactorization r x) := by
  rw [image_mass, image_mass]
  simp only [h _ _]

theorem same_statistics {q : X → Y} {r : X → Z} (h : SameFibres q r)
    (p : Distribution X) :
    entropy (imageLaw p q) = entropy (imageLaw p r) ∧
    ∀ x, mode (imageLaw p q) (Set.rangeFactorization q x) ↔
      mode (imageLaw p r) (Set.rangeFactorization r x) := by
  have e : conditionalEntropy p (Set.rangeFactorization q) =
      conditionalEntropy p (Set.rangeFactorization r) := by
    unfold conditionalEntropy
    have eq := same_mass h p
    unfold imageLaw at eq
    simp only [eq]
  constructor
  · linarith [(project p q).2.1, (project p r).2.1]
  intro x
  constructor
  · rintro best ⟨_, y, rfl⟩
    change (imageLaw p r).prob (Set.rangeFactorization r y) ≤ _
    rw [← same_mass h p, ← same_mass h p]
    exact best _
  · rintro best ⟨_, y, rfl⟩
    change (imageLaw p q).prob (Set.rangeFactorization q y) ≤ _
    rw [same_mass h p, same_mass h p]
    exact best _

open Functional Functional.Examples Analysis.GTTM

def attack (k : ℕ) : Attack := ⟨4 * k, 4, chordI.bass, chordI.soprano, chordI.bass.pitchClass⟩

def reduction (i : Fin 3) : Tree :=
  if i = 0 then .event (attack 0) else
    .join (if i = 1 then .left else .right) (.event (attack 0)) (.event (attack 1))

def chords (i : Fin 3) := (Readings.tree i).surface

def attacks (i : Fin 3) := (reduction i).surface

theorem analyses (i : Fin 3) :
    Derives cMajor .tonic (Readings.tree i) ∧
    TimeSpan .pulse (.block (attack 0) (if i = 0 then [] else [attack 1])) (reduction i) ∧
    (attacks i).map (fun a ↦ (a.bass, a.melody)) =
      (chords i).map (fun c ↦ (c.bass, c.soprano)) := by
  refine ⟨(Readings.pages i).2, ?_⟩
  fin_cases i <;> decide +kernel

theorem heads : (reduction 1).head.tick = 0 ∧ (reduction 2).head.tick = 4 := by decide

open Analysis.Semiotics (Plan)
open Analysis.Semiotics.Example

def score (i : Fin 3) : Score :=
  ⟨[⟨(chords i).flatMap fun c ↦ (Plan.parade c 1).trace.events⟩]⟩

def origins (i : Fin 3) : List Plan :=
  if i = 0 then [announcement] else if i = 1 then [announcement, announcement]
  else [procession, procession]

def trace (i : Fin 3) : Score := ⟨[⟨(origins i).flatMap fun p ↦ p.trace.events⟩]⟩

theorem intentions (i : Fin 3) : (∀ p ∈ origins i, p.admissible) ∧ trace i = score i := by
  constructor
  · fin_cases i <;> simp [origins, signal_origin.1, march_origin.1]
  fin_cases i <;> decide +kernel

theorem distinct_plans : (origins 1).map Plan.intention ≠ (origins 2).map Plan.intention ∧
    trace 1 = trace 2 := by decide +kernel

open Instruments.Keyboard Instruments.Keyboard.Melodic

def pitches (s : Score) : List SpelledPitch :=
  (s.voices.flatMap Voice.events).filterMap fun e ↦ match e with
    | .note p _ => some p
    | .rest _ => none

def stepsOf (s : Score) :=
  let ps := pitches s
  List.zipWith (fun a b ↦ (Interval.between a b).chromatic) ps ps.tail

def fingers (i : Fin 3) : List Finger :=
  if i = 0 then [0, 2, 4] else if i = 1 then [0, 2, 4, 0, 2, 4] else [0, 2, 4, 1, 2, 4]

theorem playable (i : Fin 3) : fingers i ∈ rows rightHand (stepsOf (score i)) := by
  have legal (ds : List ℤ) (j : Finger) (ys : List Finger)
      (h : Follows rightHand ds j ys) : j :: ys ∈ rows rightHand ds := (mem_rows _ _ _ _).mpr h
  fin_cases i <;> apply legal
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def performed (i : Fin 3) := ((pitches (score i)).zip (fingers i)).map Prod.fst

theorem performance : fingers 1 ≠ fingers 2 ∧ ∀ i, performed i = pitches (score i) := by
  decide +kernel

open Musiclib.Math.Topos Musiclib.Math.Topos.Presentation.SingleLeg CategoryTheory

def named : Presentation (constantSpace 3) (constantSpace 3) diagram where
  formName := "C-E-G"
  identifier := ⟨𝟙 _, fun _ ↦ Function.injective_id⟩
  leg := model.leg
  compatible := model.compatible

def observation (i : Fin 3) : Family diagram (Discrete.mk ()) := named.observe ⟨"C-E-G", i⟩

theorem coordinates (i j : Fin 3) : observation i = observation j ↔ score i = score j := by
  have e : reduce i = reduce j ↔ score i = score j := by revert i j; decide +kernel
  exact ⟨fun h ↦ e.mp (congrArg (fun s : Family diagram (Discrete.mk ()) ↦
    s.coord (Discrete.mk ())) h), fun h ↦ Family.ext rfl (fun _ ↦ e.mpr h)⟩

open Musiclib.Sound Musiclib.Sound.Identification

def source (i : Fin 3) (f : Frequency) : Source :=
  let h := (overtonePair_missing f 1 0).1.1
  if i = 2 then ⟨_, f / Frequency.octaveRatio, h.suboctave⟩ else ⟨_, f, h⟩

theorem acoustic_ambiguity (f : Frequency) :
    MissingFundamental (source 1 f).spectrum (source 1 f).pitch ∧
    ¬IsFundamental (source 2 f).spectrum (source 2 f).pitch ∧
    (source 2 f).pitch.val < (source 1 f).pitch.val ∧ heard (source 1 f) = heard (source 2 f) := by
  have h := overtonePair_missing f 1 0
  refine ⟨h, h.1.suboctave_not_fundamental, ?_, rfl⟩
  change f.val / 2 < f.val
  linarith [f.2]

def listening (tune : SpelledPitch → Frequency) (i : Fin 3) :=
  (performed i).map fun p ↦ heard (source i (tune p))

theorem sound_fibres (tune : SpelledPitch → Frequency) : SameFibres (listening tune) score := by
  intro i j
  constructor
  · intro h
    have eq := congrArg List.length h
    simp only [listening, List.length_map, performance.2] at eq
    have len : ∀ a b, (pitches (score a)).length = (pitches (score b)).length →
        score a = score b := by decide +kernel
    exact len i j eq
  intro e
  have heard_eq (k : Fin 3) (f : Frequency) :
      heard (source k f) = frequencies (overtonePair f 1 0) := by
    unfold source
    split <;> rfl
  simp only [listening, performance.2, heard_eq, e]

theorem common_fibres (tune : SpelledPitch → Frequency) :
    SameFibres chords score ∧ SameFibres attacks score ∧ SameFibres (listening tune) score ∧
    SameFibres performed score ∧ SameFibres scoreOf score ∧ SameFibres observation score ∧
    SameFibres trace score := by
  refine ⟨?_, ?_, sound_fibres tune, ?_, ?_, coordinates, ?_⟩ <;>
    unfold SameFibres <;> decide +kernel

theorem masses {q : Fin 3 → Y} (h : SameFibres q score) (p : Distribution (Fin 3)) :
    (imageLaw p q).prob (Set.rangeFactorization q 0) = p.prob 0 ∧
    (imageLaw p q).prob (Set.rangeFactorization q 1) = p.prob 1 + p.prob 2 ∧
    (mode (imageLaw p q) (Set.rangeFactorization q 0) ↔ p.prob 1 + p.prob 2 ≤ p.prob 0) := by
  have e (x : Fin 3) : (imageLaw p q).prob (Set.rangeFactorization q x) =
      (p.push scoreOf).prob (scoreOf x) := by
    rw [image_mass]
    have eq : SameFibres scoreOf score := by unfold SameFibres; decide +kernel
    simp only [Distribution.push, h _ _, eq _ _]
  rw [e, e, ← Readings.threshold]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf]
  · norm_num [Distribution.push, Fin.sum_univ_succ, scoreOf]
  constructor
  · intro best y
    obtain ⟨i, rfl⟩ : ∃ i, scoreOf i = y := by cases y; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [← e, ← e]
    exact best _
  rintro best ⟨_, y, rfl⟩
  change (imageLaw p q).prob (Set.rangeFactorization q y) ≤ _
  rw [e, e]
  exact best _

theorem reversal {q : Fin 3 → Y} (h : SameFibres q score) :
    mode readings 0 ∧ -Real.log (readings.prob 0) < -Real.log (readings.prob 1) ∧
    -Real.log (readings.prob 1) < -Real.log (readings.prob 2) ∧
    (imageLaw readings q).prob (Set.rangeFactorization q 1) = 7 / 12 ∧
    ¬mode (imageLaw readings q) (Set.rangeFactorization q 0) ∧
    entropy (imageLaw readings q) < entropy readings := by
  obtain ⟨_, mass, threshold⟩ := masses h readings
  refine ⟨merged_readings.1, reading_costs.1, reading_costs.2, ?_, ?_, ?_⟩
  · rw [mass]; norm_num [readings]
  · rw [threshold]; norm_num [readings]
  exact entropy_collision _ _ (x := 2) (y := 1) (by norm_num [readings])
    (by norm_num [readings]) merged_readings.2.1.ne (Subtype.ext ((h 2 1).mpr rfl))

end Musiclib.Syntax.Bridges.SharedScore
