import Syntax.Harmony.LeadingToneGrammar
import Syntax.Harmony.Score
import Mathlib.Algebra.Order.Ring.NNRat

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
  (a.kind.tertian? a.key).map fun c ↦ ⟨c.root, c.third, c.fifth⟩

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
  leadingColumns.map fun c ↦ (c.duration, c.analysis)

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

private theorem scan_spec {s : Score} {t : Duration} {plan : List (Duration × Harmony.Analysis)}
    {xs : List (Moment Harmony.Analysis)} (h : scan s t plan = some xs) :
    xs.map (fun x ↦ (x.stop - x.start, x.label)) = plan ∧
    (∀ x ∈ xs, x.start < x.stop ∧ readVoicing s x.start x.stop = some x.notes) ∧
    (∀ x ∈ xs.head?, x.start = t) ∧
    ∀ p ∈ xs.zip xs.tail, p.1.stop = p.2.start := by
  induction plan generalizing t xs with
  | nil =>
    rw [scan] at h
    split at h <;> simp_all
  | cons entry plan ih =>
    obtain ⟨d, a⟩ := entry
    by_cases hd : 0 < d
    · simp [scan, guard, hd, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, ys, hy, rfl⟩ := h
      obtain ⟨labels, notes, first, pairs⟩ := ih hy
      have pos := lt_add_of_pos_right t hd
      have elapsed : t + d - t = d := by
        apply add_left_cancel (a := t)
        rw [add_tsub_cancel_of_le pos.le]
      refine ⟨by simp only [List.map_cons, elapsed, labels], ?_, by simp, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨pos, hv⟩
        · exact notes x hx
      · cases ys with
        | nil => simp
        | cons y ys =>
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact (first y (by simp)).symm
          · exact pairs p hp
    · simp [scan, guard, hd] at h

private theorem read_scan {s : Score} {plan : List (Duration × Harmony.Analysis)}
    {xs : List (Moment Harmony.Analysis)} (h : readScore s plan = some xs) :
    scan s 0 plan = some xs := by
  simp [readScore, guard, Option.bind_eq_some_iff] at h
  exact h.2.2.2

theorem readback_plan {s : Score} {plan : List (Duration × Harmony.Analysis)}
    {xs : List (Moment Harmony.Analysis)} (h : readScore s plan = some xs) :
    xs.map (fun x ↦ (x.stop - x.start, x.label)) = plan :=
  (scan_spec (read_scan h)).1

theorem readback_surface_alignment {s : Score} {tree : MusicTree Functional.Triad}
    {columns : List FunctionColumn} {xs : List (Moment Harmony.Analysis)}
    (hTree : tree.surface = columns.map FunctionColumn.triad)
    (hRead : readScore s (columns.map fun c ↦ (c.duration, c.analysis)) = some xs)
    (hTriads : ∀ c ∈ columns, analysisTriad? c.analysis = some c.triad) :
    tree.surface.map some = xs.map (fun x ↦ analysisTriad? x.label) := by
  have labels : xs.map Moment.label = columns.map FunctionColumn.analysis := by
    simpa [List.map_map, Function.comp_def] using
      congrArg (List.map Prod.snd) (readback_plan hRead)
  calc
    tree.surface.map some = (columns.map FunctionColumn.analysis).map analysisTriad? := by
      rw [hTree, List.map_map, List.map_map]
      exact List.map_congr_left fun c hc ↦ (hTriads c hc).symm
    _ = _ := by rw [← labels, List.map_map]; rfl

private theorem sound_index {s : Score} {i : Fin 4} {t u : Duration} {p : SpelledPitch}
    (h : sound? t u (Schenker.SATB.line s i) = some p) : ∃ n, eventOrigin s i n t u p := by
  obtain ⟨e, he, cover⟩ := sound_origin h
  exact ⟨e.index, e, he, rfl, cover⟩

theorem readback_origins {s : Score} {plan : List (Duration × Harmony.Analysis)}
    {xs : List (Moment Harmony.Analysis)} (h : readScore s plan = some xs)
    {x : Moment Harmony.Analysis} (hx : x ∈ xs) :
    x.start < x.stop ∧
    (∃ n, eventOrigin s 0 n x.start x.stop x.notes.soprano) ∧
    (∃ n, eventOrigin s 1 n x.start x.stop x.notes.alto) ∧
    (∃ n, eventOrigin s 2 n x.start x.stop x.notes.tenor) ∧
    (∃ n, eventOrigin s 3 n x.start x.stop x.notes.bass) := by
  obtain ⟨pos, hv⟩ := (scan_spec (read_scan h)).2.1 x hx
  simp [readVoicing, Option.bind_eq_some_iff] at hv
  obtain ⟨_, hs, _, ha, _, ht, _, hb, eq⟩ := hv
  rw [← eq]
  exact ⟨pos, sound_index hs, sound_index ha, sound_index ht, sound_index hb⟩

theorem readback_adjacent {s : Score} {plan : List (Duration × Harmony.Analysis)}
    {xs : List (Moment Harmony.Analysis)} (h : readScore s plan = some xs)
    (ok : profileReading xs = true) {x y : Moment Harmony.Analysis}
    (pair : (x, y) ∈ xs.zip xs.tail) :
    x.stop = y.start ∧ partWriting chorale x.label y.label x.notes y.notes = true ∧
      ∀ m ∈ movements x.notes y.notes, leadingResolution x.label y.label m = true := by
  have hw : partWriting chorale x.label y.label x.notes y.notes = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 (x, y) pair
  refine ⟨(scan_spec (read_scan h)).2.2.2 (x, y) pair, hw, ?_⟩
  intro m hm
  have hmoves : tendencies x.label y.label x.notes y.notes = true :=
    (Bool.and_eq_true_iff.mp hw).2
  have checked := List.all_eq_true.mp hmoves m hm
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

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
      leadingMoments.map (fun x ↦ analysisTriad? x.label) ∧
    leadingMoments.map Moment.notes = leadingColumns.map FunctionColumn.notes ∧
    profileReading leadingMoments = true := by
  refine ⟨leading_tree_derives, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · decide +kernel
  · decide +kernel
  · exact readback_surface_alignment (s := leadingScore) (tree := leadingTree)
      (columns := leadingColumns) (xs := leadingMoments) rfl (by decide +kernel)
      (by
        intro c hc
        simp [leadingColumns] at hc
        rcases hc with rfl | rfl <;> decide +kernel)
  · rfl
  · decide +kernel

theorem wrong_resolution_same_tree_but_score_fails :
    Derives .leadingTone cMajor.tonic .tonic leadingTree ∧
    readScore wrongResolutionScore leadingPlan = some wrongResolutionMoments ∧
    leadingTree.surface.map some =
      wrongResolutionMoments.map (fun x ↦ analysisTriad? x.label) ∧
    wrongResolutionMoments.map Moment.notes =
      [leadingVoicing, wrongResolution] ∧
    profileReading wrongResolutionMoments = false := by
  refine ⟨leading_tree_derives, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · exact readback_surface_alignment (s := wrongResolutionScore) (tree := leadingTree)
      (columns := leadingColumns) (xs := wrongResolutionMoments) rfl (by decide +kernel)
      (by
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
    v.pitches.all (fun p ↦
      (dominantChord cMajor.tonic .viiDim).tones.any (sameSpelling p)) = true := by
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
