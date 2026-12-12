import Syntax.Styles.Film
import Syntax.Styles.Game
import Syntax.Analysis.Narrative

namespace Musiclib.Syntax.Styles
open Musiclib.Core

namespace Film
open Musiclib.Syntax.Fugue

structure Excerpt where
  skip : ℕ
  count : ℕ
  tick : ℕ

def Excerpt.clip (e : Excerpt) (a : Cue) : Cue :=
  { a with theme := (a.theme.drop e.skip).take e.count }

abbrev Placed (clock : Clock) (e : Excerpt) (a b : Cue) (v : Variation) :=
  e.skip + e.count ≤ a.theme.length ∧ e.count < a.theme.length ∧
  (∀ n ∈ a.theme, 0 < n.2) ∧ Recurrence v (e.clip a) b ∧ Sync clock 0 e.tick b.frame

theorem fixed_return {clock : Clock} {e : Excerpt} {a b c : Cue} {v w : Variation}
    (h : Placed clock e a b v) (k : Placed clock e a c w) :
    b.frame = c.frame ∧ b.theme.length = e.count ∧ c.theme.length = e.count := by
  have size : (e.clip a).theme.length = e.count := by
    have bound := h.1
    simp only [Excerpt.clip, List.length_take, List.length_drop]
    omega
  exact ⟨exact_frame h.2.2.2.2 k.2.2.2.2, (recurrence_size h.2.2.2.1).symm.trans size,
    (recurrence_size k.2.2.2.1).symm.trans size⟩

private def firstCue : Cue :=
  ⟨"故乡",12,[(⟨.C,0,4⟩,1),(⟨.E,0,4⟩,1),(⟨.G,0,4⟩,2),(⟨.C,0,5⟩,2)]⟩
private def laterCue : Cue := ⟨"故乡",96,[(⟨.F,1,4⟩,2),(⟨.A,0,4⟩,4)]⟩

theorem excerpt_return :
    let clock : Clock := ⟨24,120,480⟩
    let v : Variation := ⟨false,2,2⟩
    Placed clock ⟨1,2,3840⟩ firstCue laterCue v ∧
    ¬ Placed clock ⟨0,2,3840⟩ firstCue laterCue v ∧
    ¬ Placed clock ⟨1,2,3840⟩ firstCue { laterCue with frame := 95 } v ∧
    ¬ Placed clock ⟨1,2,3840⟩ firstCue { laterCue with referent := "来客" } v := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

def playback (c : Clock) (offset tick : ℕ) := offset + frameAt c tick

theorem playback_mono (c : Clock) (offset : ℕ) : Monotone (playback c offset) := by
  intro a b h
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 60 h)) _)) offset

theorem exact_order {c : Clock} {a b m n : ℕ} (h : a ≤ b)
    (ha : Sync c 0 a m) (hb : Sync c 0 b n) : m ≤ n := by
  have le := playback_mono c 0 h
  unfold playback at le
  unfold Sync at ha hb
  omega

def visible (first last : ℕ) (frames : List ℕ) :=
  frames.filter fun f ↦ decide (first ≤ f ∧ f < last)

theorem timing_controls :
    let c : Clock := ⟨24,120,480⟩
    playback c 0 0 = playback c 0 1 ∧ playback c 1 480 ≠ playback c 0 480 ∧
    frameAt ⟨24,60,480⟩ 480 = 2 * frameAt c 480 ∧
    visible 12 48 [0,12,12,48] = [12,12] ∧ ¬ Sync c 0 480 (playback c 1 480) := by
  decide +kernel

namespace Screening
open Musiclib.Syntax.Analysis.Narrative Musiclib.Syntax.Analysis.Semiotics

structure Appearance where
  observation : Observation
  theme : Subject
  second : ℚ
  frame : ℕ

def voice (xs : Subject) : Voice := ⟨xs.map fun x ↦ .note x.1 x.2⟩

def seconds (c : Clock) (tick : ℕ) : ℚ :=
  ((tick * 60 : ℕ) : ℚ) / ((c.bpm * c.ticksPerBeat : ℕ) : ℚ)

abbrev Displayed (c : Clock) (warp : ℕ → ℕ) (piece : Voice) (a : Appearance) :=
  Observed piece (1 / (c.ticksPerBeat : Duration)) a.observation ∧
  a.observation.fragment = voice a.theme ∧
  a.second = seconds c (warp a.observation.pulse) ∧
  Sync c 0 (warp a.observation.pulse) a.frame

abbrev Changed (v : Variation) (a b : Appearance) :=
  a.observation.pulse < b.observation.pulse ∧ 2 ≤ a.theme.length ∧
  (∀ n ∈ a.theme, 0 < n.2) ∧ 0 < v.timeFactor ∧
  a.theme.map (transformed v) = b.theme.map coordinates

theorem displayed_order {c : Clock} {warp : ℕ → ℕ} {piece : Voice} {a b : Appearance}
    (ha : Displayed c warp piece a) (hb : Displayed c warp piece b) (hw : Monotone warp)
    (h : a.observation.pulse ≤ b.observation.pulse) :
    a.second ≤ b.second ∧ a.frame ≤ b.frame := by
  refine ⟨?_, exact_order (hw h) ha.2.2.2 hb.2.2.2⟩
  rw [ha.2.2.1, hb.2.2.1]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right 60 (hw h)))
    (Nat.cast_nonneg _)

def slow (t : ℕ) := t + (t - 960)

theorem slow_mono : Monotone slow := by
  intro x y h
  unfold slow
  omega

private def c : Clock := ⟨24,120,480⟩
private def original : Subject := [(⟨.C,0,4⟩,1),(⟨.E,0,4⟩,1),(⟨.G,0,4⟩,2)]
private def reprise : Subject := [(⟨.D,0,4⟩,2),(⟨.F,1,4⟩,2),(⟨.A,0,4⟩,4)]
private def piece : Voice := ⟨(voice original).events ++ (voice reprise).events⟩
private def a : Appearance := ⟨⟨0,0,voice original⟩,original,0,0⟩
private def b : Appearance := ⟨⟨3,1920,voice reprise⟩,reprise,3,72⟩

theorem changed_return : Displayed c slow piece a ∧ Displayed c slow piece b ∧
    Changed ⟨false,2,2⟩ a b ∧ ¬ Changed ⟨false,1,2⟩ a b ∧
    ¬ Displayed c id piece b ∧ ¬ Displayed c slow piece { b with frame := 71 } ∧
    ¬ Displayed c slow piece { b with second := 2 } ∧
    ¬ Displayed c slow piece { b with observation := { b.observation with offset := 2 } } := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem changed_readings :
    Supported b.observation (some ⟨"队伍",2,.announcement,Example.trumpet⟩) ∧
    Supported b.observation (some ⟨"队伍",2,.procession,Example.parade⟩) ∧
    Supported b.observation none := by
  unfold Supported
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end Screening
end Film

namespace Game

structure Band where
  lower : ℕ
  upper : ℕ
  bar : ℕ
  limit : ℕ
  quiet : Segment
  alert : Segment

def Band.update (b : Band) (active : Bool) (level : ℕ) : Bool :=
  if b.upper ≤ level then true else if level ≤ b.lower then false else active

def Band.select (b : Band) (active : Bool) := if active then b.alert else b.quiet

theorem hold {b : Band} {x : ℕ} (inside : b.lower < x ∧ x < b.upper) (active : Bool) :
    b.update active x = active := by
  simp [Band.update,not_le.mpr inside.1,not_le.mpr inside.2]

structure Request where
  level : ℕ
  beat : ℕ
  playback : Segment

def run (b : Band) (active : Bool) : List Request → Bool
  | [] => true
  | r :: rs =>
    let next := b.update active r.level
    let a := b.select active
    decide (b.lower < b.upper ∧ r.playback = b.select next ∧
      NextBar b.bar r.beat a.bars) &&
    (if active = next then decide (Loop b.bar b.limit a)
     else decide (Transition b.bar b.limit r.beat a r.playback)) && run b next rs

theorem fixed_playback {b : Band} {active : Bool} {r : Request} {rs : List Request}
    (h : run b active (r :: rs) = true) (inside : b.lower < r.level ∧ r.level < b.upper) :
    r.playback = b.select active ∧ run b active rs = true := by
  rw [run] at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp h₁).1
  exact ⟨hp.2.1.trans (congrArg b.select (hold inside active)),by simpa [hold inside] using h₂⟩

private def soft : Segment := ⟨100,1,⟨[⟨[.note ⟨.C,0,3⟩ 4]⟩]⟩⟩
private def loud : Segment := ⟨100,1,⟨[⟨[.note ⟨.D,0,3⟩ 4]⟩]⟩⟩
private def band : Band := ⟨40,70,4,2,soft,loud⟩

theorem hysteresis : run band false [⟨50,2,soft⟩,⟨70,3,loud⟩,⟨50,2,loud⟩,⟨40,4,soft⟩] = true ∧
    run band false [⟨70,3,loud⟩,⟨50,2,soft⟩] = false ∧
    run band false [⟨70,5,loud⟩] = false ∧
    run { band with limit := 1 } false [⟨70,3,loud⟩] = false := by decide +kernel

def recorded (b : Band) (active : Bool) (log : List Request) :=
  !log.isEmpty && run b active log

theorem recorded_controls : recorded band false [] = false ∧
    recorded band false [⟨70,3,loud⟩,⟨50,2,loud⟩,⟨40,4,soft⟩] = true ∧
    recorded band false [⟨70,3,loud⟩,⟨50,2,soft⟩,⟨40,4,soft⟩] = false := by decide +kernel

end Game
end Musiclib.Syntax.Styles
