import Syntax.Harmony.LeadingToneGrammar
import Syntax.Harmony.Score

namespace Musiclib.Syntax.Harmony.LeadingToneVoicing

open Musiclib.Core
open Musiclib.Syntax.Functional
open Musiclib.Syntax.Functional.LeadingToneGrammar

def cMajor : Key := Harmony.Examples.cMajor

def leadingRoot : SpelledPitch := offset cMajor.tonic 6 11

def leadingTriad : Functional.Triad :=
  ⟨leadingRoot, offset leadingRoot 2 3, offset leadingRoot 4 6⟩

def triadChord (c : Functional.Triad) : Harmony.Chord :=
  ⟨c.bass, c.middle, c.soprano, none⟩

def leadingAnalysis : Harmony.Analysis := ⟨cMajor, .primary .viiDim, .root⟩

def tonicAnalysis : Harmony.Analysis := ⟨cMajor, .natural 0 .triad, .root⟩

def spellingPreserving (c : Triad) (v : Voicing) : Prop :=
  (∀ p ∈ v.pitches, spelling p = spelling c.bass ∨
    spelling p = spelling c.middle ∨ spelling p = spelling c.soprano) ∧
  spelling v.bass = spelling c.bass

def viiDimAvoidRootDoubling : Practice :=
  { chorale with doubleRoot := false }

def leadingVoicing : Voicing :=
  ⟨⟨.D, 0, 5⟩, ⟨.F, 0, 4⟩, ⟨.D, 0, 4⟩, ⟨.B, 0, 3⟩⟩

def tonicVoicing : Voicing :=
  ⟨⟨.C, 0, 5⟩, ⟨.G, 0, 4⟩, ⟨.E, 0, 4⟩, ⟨.C, 0, 4⟩⟩

def wrongBass : Voicing := { leadingVoicing with tenor := ⟨.B, 0, 3⟩, bass := ⟨.D, 0, 3⟩ }

def wrongResolution : Voicing := { tonicVoicing with bass := ⟨.C, 0, 3⟩ }

def analysisTriad? (a : Harmony.Analysis) : Option Functional.Triad :=
  (a.kind.tertian? a.key).map fun c => ⟨c.root, c.third, c.fifth⟩

structure FunctionColumn where
  duration : Duration
  analysis : Harmony.Analysis
  triad : Functional.Triad
  notes : Voicing
  deriving DecidableEq

def leadingColumns : List FunctionColumn :=
  [⟨1, leadingAnalysis, leadingTriad, leadingVoicing⟩,
    ⟨1, tonicAnalysis, Functional.Examples.chordI, tonicVoicing⟩]

def leadingPlan : List (Duration × Harmony.Analysis) :=
  leadingColumns.map fun c => (c.duration, c.analysis)

def leadingTree : MusicTree Functional.Triad :=
  .join .right (.event leadingTriad) (.event Functional.Examples.chordI)

def leadingScore : Score := ⟨[
  Harmony.Examples.pair leadingVoicing.soprano tonicVoicing.soprano,
  Harmony.Examples.pair leadingVoicing.alto tonicVoicing.alto,
  Harmony.Examples.pair leadingVoicing.tenor tonicVoicing.tenor,
  Harmony.Examples.pair leadingVoicing.bass tonicVoicing.bass]⟩

def wrongResolutionScore : Score := ⟨[
  Harmony.Examples.pair leadingVoicing.soprano wrongResolution.soprano,
  Harmony.Examples.pair leadingVoicing.alto wrongResolution.alto,
  Harmony.Examples.pair leadingVoicing.tenor wrongResolution.tenor,
  Harmony.Examples.pair leadingVoicing.bass wrongResolution.bass]⟩

def leadingMoments : List (Moment Harmony.Analysis) := [
  ⟨0, 1, leadingAnalysis, leadingVoicing⟩,
  ⟨1, 2, tonicAnalysis, tonicVoicing⟩]

def wrongResolutionMoments : List (Moment Harmony.Analysis) := [
  ⟨0, 1, leadingAnalysis, leadingVoicing⟩,
  ⟨1, 2, tonicAnalysis, wrongResolution⟩]

def eventOrigin (s : Score) (i : Fin 4) (n : Nat) (t u : Duration)
    (p : SpelledPitch) : Prop :=
  ∃ e ∈ Schenker.SATB.line s i,
    e.index = n ∧ e.start ≤ t ∧ u ≤ e.stop ∧ e.pitch = some p

def columnPractice (a : Harmony.Analysis) : Practice :=
  if a = leadingAnalysis then viiDimAvoidRootDoubling else chorale

def profileReading (xs : List (Moment Harmony.Analysis)) : Bool :=
  xs.all (fun x ↦ realization (columnPractice x.label) x.label x.notes) &&
    adjacent (fun x y ↦ partWriting chorale x.label y.label x.notes y.notes) xs

theorem readback_surface_alignment {s : Score} {tree : MusicTree Functional.Triad}
    {columns : List FunctionColumn} {xs : List (Moment Harmony.Analysis)}
    (hTree : tree.surface = columns.map FunctionColumn.triad)
    (hRead : readScore s (columns.map fun c => (c.duration, c.analysis)) = some xs)
    (hLabels : xs.map Moment.label = columns.map FunctionColumn.analysis)
    (hTriads : ∀ c ∈ columns, analysisTriad? c.analysis = some c.triad) :
    tree.surface.map some = xs.map (fun x => analysisTriad? x.label) := by
  calc
    tree.surface.map some = columns.map (fun c => some c.triad) := by
      rw [hTree]
      induction columns with
      | nil => rfl
      | cons c columns ih => simp
    _ = columns.map (fun c => analysisTriad? c.analysis) := by
      apply List.map_congr_left
      intro c hc
      exact (hTriads c hc).symm
    _ = xs.map (fun x => analysisTriad? x.label) := by
      calc
        columns.map (fun c => analysisTriad? c.analysis) =
            (columns.map FunctionColumn.analysis).map analysisTriad? := by
          induction columns with
          | nil => rfl
          | cons c columns ih => simp
        _ = (xs.map Moment.label).map analysisTriad? := by rw [hLabels]
        _ = xs.map (fun x => analysisTriad? x.label) := by
          induction xs with
          | nil => rfl
          | cons x xs ih => simp

theorem cMajor_viiDim_chord :
    dominantChord cMajor.tonic .viiDim = triadChord leadingTriad := by
  decide +kernel

theorem leading_triad_realizes : LeadingToneRealizes cMajor.tonic leadingTriad := by
  decide +kernel

theorem leading_terminal_derives :
    Derives .leadingTone cMajor.tonic .dominant (.event leadingTriad) :=
  .terminal (Or.inr leading_triad_realizes)

theorem leading_tree_derives :
    Derives .leadingTone cMajor.tonic .tonic leadingTree :=
  .resolve leading_terminal_derives (by decide +kernel)

theorem leading_score_origins :
    eventOrigin leadingScore 0 0 0 1 leadingVoicing.soprano ∧
    eventOrigin leadingScore 1 0 0 1 leadingVoicing.alto ∧
    eventOrigin leadingScore 2 0 0 1 leadingVoicing.tenor ∧
    eventOrigin leadingScore 3 0 0 1 leadingVoicing.bass ∧
    eventOrigin leadingScore 0 1 1 2 tonicVoicing.soprano ∧
    eventOrigin leadingScore 1 1 1 2 tonicVoicing.alto ∧
    eventOrigin leadingScore 2 1 1 2 tonicVoicing.tenor ∧
    eventOrigin leadingScore 3 1 1 2 tonicVoicing.bass := by
  simp [eventOrigin, Schenker.SATB.line, leadingScore, Harmony.Examples.pair,
    leadingVoicing, tonicVoicing, TimedEvent.stop, TimedEvent.pitch, Event.duration,
    Musiclib.Syntax.timeline,
    Musiclib.Syntax.timeline.scan]
  all_goals decide +kernel

theorem leading_score_surface_alignment :
    Derives .leadingTone cMajor.tonic .tonic leadingTree ∧
    leadingTree.surface = leadingColumns.map FunctionColumn.triad ∧
    readScore leadingScore leadingPlan = some leadingMoments ∧
    leadingMoments.map Moment.label = leadingColumns.map FunctionColumn.analysis ∧
    leadingTree.surface.map some =
      leadingMoments.map (fun x => analysisTriad? x.label) ∧
    leadingMoments.map Moment.notes = leadingColumns.map FunctionColumn.notes ∧
    profileReading leadingMoments = true := by
  refine ⟨leading_tree_derives, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · decide +kernel
  · decide +kernel
  · exact readback_surface_alignment (s := leadingScore) (tree := leadingTree)
      (columns := leadingColumns) (xs := leadingMoments) rfl (by decide +kernel)
      (by decide +kernel) (by
        intro c hc
        simp [leadingColumns] at hc
        rcases hc with rfl | rfl <;> decide +kernel)
  · rfl
  · decide +kernel

theorem wrong_resolution_same_tree_but_score_fails :
    Derives .leadingTone cMajor.tonic .tonic leadingTree ∧
    readScore wrongResolutionScore leadingPlan = some wrongResolutionMoments ∧
    leadingTree.surface.map some =
      wrongResolutionMoments.map (fun x => analysisTriad? x.label) ∧
    wrongResolutionMoments.map Moment.notes =
      [leadingVoicing, wrongResolution] ∧
    profileReading wrongResolutionMoments = false := by
  refine ⟨leading_tree_derives, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · exact readback_surface_alignment (s := wrongResolutionScore) (tree := leadingTree)
      (columns := leadingColumns) (xs := wrongResolutionMoments) rfl (by decide +kernel)
      (by decide +kernel) (by
        intro c hc
        simp [leadingColumns] at hc
        rcases hc with rfl | rfl <;> decide +kernel)
  · rfl
  · decide +kernel

theorem spellingPreserving.impliesChordMembers {c : Functional.Triad} {v : Voicing}
    (h : spellingPreserving c v) :
    v.pitches.all (fun p ↦ (triadChord c).tones.any (sameSpelling p)) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  rcases h.1 p hp with hb | hm | hs
  · have e : sameSpelling p c.bass = true := by
      change decide (spelling p = spelling c.bass) = true
      exact decide_eq_true_eq.mpr hb
    simp [triadChord, Chord.tones, e]
  · have e : sameSpelling p c.middle = true := by
      change decide (spelling p = spelling c.middle) = true
      exact decide_eq_true_eq.mpr hm
    simp [triadChord, Chord.tones, e]
  · have e : sameSpelling p c.soprano = true := by
      change decide (spelling p = spelling c.soprano) = true
      exact decide_eq_true_eq.mpr hs
    simp [triadChord, Chord.tones, e]

theorem leading_spelling_implies_vii_members {v : Voicing}
    (h : spellingPreserving leadingTriad v) :
    v.pitches.all (fun p ↦ (dominantChord cMajor.tonic .viiDim).tones.any (sameSpelling p)) = true := by
  rw [cMajor_viiDim_chord]
  exact h.impliesChordMembers

theorem leading_spelling_implies_root_bass {v : Voicing}
    (h : spellingPreserving leadingTriad v) :
    sameSpelling (dominantChord cMajor.tonic .viiDim).root v.bass = true := by
  rw [cMajor_viiDim_chord]
  have hb := h.2
  change decide (spelling leadingTriad.bass = spelling v.bass) = true
  exact decide_eq_true_eq.mpr hb.symm

theorem leading_voicing_spelling : spellingPreserving leadingTriad leadingVoicing := by
  unfold spellingPreserving
  decide +kernel

theorem viiDim_root_copy_conflict {r : Practice} {k : Key} {v : Voicing}
    (hdouble : r.doubleRoot = true)
    (h : realization r ⟨k, .primary .viiDim, .root⟩ v = true) : False := by
  have hc := (Bool.and_eq_true_iff.mp h).2
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have one : v.copies (offset k.tonic 6 11) ≤ 1 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hn).1
  cases hf : v.has (offset k.tonic 10 17) <;>
    simp [complete, Kind.tertian?, distributed, dominantChord, hf, hdouble] at hc <;> omega

theorem chorale_rejects_root_viiDim (k : Key) (v : Voicing) :
    realization chorale ⟨k, .primary .viiDim, .root⟩ v = false :=
  Bool.eq_false_iff.mpr (viiDim_root_copy_conflict rfl)

theorem leading_voicing_realization :
    realization viiDimAvoidRootDoubling leadingAnalysis leadingVoicing = true := by
  decide +kernel

theorem leading_voicing_grammar_and_realization :
    Derives .leadingTone cMajor.tonic .dominant (.event leadingTriad) ∧
    spellingPreserving leadingTriad leadingVoicing ∧
    realization viiDimAvoidRootDoubling leadingAnalysis leadingVoicing = true := by
  exact ⟨leading_terminal_derives, leading_voicing_spelling, leading_voicing_realization⟩

theorem cMajor_progression :
    realization viiDimAvoidRootDoubling leadingAnalysis leadingVoicing = true ∧
    realization chorale tonicAnalysis tonicVoicing = true ∧
    partWriting chorale leadingAnalysis tonicAnalysis leadingVoicing tonicVoicing = true := by
  decide +kernel

theorem wrong_bass_rejected :
    ¬ spellingPreserving leadingTriad wrongBass ∧
    realization chorale { leadingAnalysis with inversion := .first } wrongBass = true ∧
    realization viiDimAvoidRootDoubling leadingAnalysis wrongBass = false := by
  unfold spellingPreserving
  decide +kernel

theorem wrong_resolution_rejected :
    realization chorale tonicAnalysis wrongResolution = true ∧
    voiceLeading chorale leadingVoicing wrongResolution = true ∧
    tendencies leadingAnalysis tonicAnalysis leadingVoicing wrongResolution = false ∧
    partWriting chorale leadingAnalysis tonicAnalysis leadingVoicing wrongResolution = false := by
  decide +kernel

end Musiclib.Syntax.Harmony.LeadingToneVoicing
