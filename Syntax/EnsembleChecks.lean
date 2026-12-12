import Math.Meter.Grid
import Syntax.Harmony.Score
import Syntax.Instruments.Ensemble
import Syntax.Phrase.Classical
import Syntax.Conditional

/-! # 固定声部的四部和声题

给定声部可以是任意一部。所有判据读同一张实音谱。各和声窗口由谱例指定，
外声部的乐句终止另按同节奏大调模型检查。
-/

namespace Musiclib.Syntax.Harmony
open Musiclib.Core Musiclib.Meter

structure Exercise where
  practice : Practice
  given : Fin 4
  melody : Voice
  bars : List Signature
  plan : List (Duration × Analysis)
  ending : Cadence

namespace Exercise

def span (e : Exercise) := (e.bars.map Signature.duration).sum

def accepts (e : Exercise) (s : Score) : Bool :=
  !e.bars.isEmpty && e.bars.all (fun m ↦ decide m.Valid) &&
  decide (s.voices[e.given.val]? = some e.melody) && decide (s.duration = e.span) &&
  cadentialScore e.practice s e.plan e.ending

theorem fixed_voice {e : Exercise} {s : Score} (h : e.accepts s = true) :
    s.voices[e.given.val]? = some e.melody ∧ s.duration = e.span := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

theorem harmonized {e : Exercise} {s : Score} (h : e.accepts s = true) :
    checks e.practice s e.plan = true := by
  have hc : cadentialScore e.practice s e.plan e.ending = true := (Bool.and_eq_true_iff.mp h).2
  unfold checks
  unfold cadentialScore at hc
  cases hr : readScore s e.plan with
  | none => simp [hr] at hc
  | some xs =>
    rw [hr] at hc
    exact (Bool.and_eq_true_iff.mp hc).1

open Instruments in
theorem written_span (e : Exercise) (parts : List Part)
    (h : e.accepts (concertScore parts) = true) : (writtenScore parts).duration = e.span := by
  rw [← concert_duration]
  exact (fixed_voice h).2

noncomputable def conditional {α : Type} (e : Exercise) (score : α → Score) (cost : α → ℝ) :
    Musiclib.Cognition.Ensemble.Model α := ⟨fun i ↦ e.accepts (score i), cost⟩

theorem supported_completion {α : Type} [Fintype α] (e : Exercise) (score : α → Score)
    (cost : α → ℝ) (t : Musiclib.Cognition.Ensemble.Temperature)
    (h : ∃ i, (e.conditional score cost).allowed i) (i : α)
    (hp : 0 < ((e.conditional score cost).law t h).prob i) :
    (score i).voices[e.given.val]? = some e.melody ∧ checks e.practice (score i) e.plan = true := by
  have ha : e.accepts (score i) = true := ((e.conditional score cost).support t h i).mp hp
  exact ⟨(fixed_voice ha).1, harmonized ha⟩

end Exercise

namespace Examples

def cadenceTask : Exercise :=
  ⟨chorale, 0, pair ⟨.B,0,4⟩ ⟨.C,0,5⟩, [⟨2,[1,1]⟩], authenticPlan, .perfectAuthentic⟩

def outer (s : Score) : Option Phrase.Passage := do
  let u ← s.voices[0]?
  let b ← s.voices[3]?
  return ⟨u,b⟩

theorem inner_parts_matter :
    outer authentic = outer wrongSeventh ∧
    (outer authentic).bind (fun p ↦ p.cadence? cMajor.tonic) = some .perfect ∧
    cadenceTask.accepts authentic = true ∧ cadenceTask.accepts wrongSeventh = false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem seventh_diagnosis :
    (match readScore wrongSeventh authenticPlan with
    | some [x,y] =>
      realization chorale x.label x.notes && realization chorale y.label y.notes &&
      connects x.label y.label && voiceLeading chorale x.notes y.notes &&
      endsWithCadence .perfectAuthentic [x,y] &&
      (movements x.notes y.notes).all (fun m ↦
        leadingResolution x.label y.label m && alteredResolution x.label m) &&
      decide ((movements x.notes y.notes).filter
        (fun m ↦ !seventhResolution x.label y.label m) = [⟨⟨.F,0,4⟩,⟨.G,0,4⟩⟩])
    | _ => false) = true := by decide +kernel

def twoAnswers : Bool → Score
  | true => authentic
  | false => wrongSeventh

theorem cadence_probability (cost : Bool → ℝ) (t : Musiclib.Cognition.Ensemble.Temperature) :
    ∃ h : ∃ i, (cadenceTask.conditional twoAnswers cost).allowed i,
      let p := (cadenceTask.conditional twoAnswers cost).law t h
      p.prob true = 1 ∧ p.prob false = 0 := by
  have h : ∃ i, (cadenceTask.conditional twoAnswers cost).allowed i :=
    ⟨true, inner_parts_matter.2.2.1⟩
  refine ⟨h, ?_⟩
  let p := (cadenceTask.conditional twoAnswers cost).law t h
  have rejected : p.prob false = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (p.nonneg false)
    intro hp
    have ha : cadenceTask.accepts wrongSeventh = true :=
      ((cadenceTask.conditional twoAnswers cost).support t h false).mp hp
    exact Bool.false_ne_true (inner_parts_matter.2.2.2.symm.trans ha)
  exact ⟨by simpa [Fintype.sum_bool, rejected] using p.total, rejected⟩

theorem same_chords_wrong_assignment :
    { cadenceTask with bars := [⟨2,[1,1,1]⟩] }.accepts authentic = false ∧
    { cadenceTask with given := 2 }.accepts authentic = false := by
  constructor <;> decide +kernel

theorem bare_fifths :
    let emptyThird : Voicing := ⟨⟨.G,0,4⟩, ⟨.C,0,4⟩, ⟨.G,0,3⟩, ⟨.C,0,3⟩⟩
    let filled : Voicing := {emptyThird with tenor := ⟨.E,0,3⟩}
    (registers chorale emptyThird && ordered emptyThird && spaced chorale emptyThird) = true ∧
      realization chorale tonic emptyThird = false ∧ realization chorale tonic filled = true := by
  decide +kernel

end Examples
end Musiclib.Syntax.Harmony
