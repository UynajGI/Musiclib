import Syntax.Functional
import Core.Time

/-! # 功能句法的识别与谱面核对 -/

namespace Musiclib.Syntax.Functional
open Musiclib.Core

private def single (key : SpelledPitch) (f : Region) : MusicTree Triad → Bool
  | .event c => decide (Realizes key f c)
  | .join _ _ _ => false

private theorem single_iff (k : SpelledPitch) (f : Region) (t : MusicTree Triad) :
    single k f t = true ↔ ∃ c, t = .event c ∧ Realizes k f c := by
  cases t <;> simp [single]

def recognize (k : SpelledPitch) : MusicTree Triad → Region → Bool
  | .event c, f => decide (Realizes k f c)
  | .join side l r, f =>
    (recognize k l f && recognize k r f) ||
    (decide (side = .right ∧ f = .tonic) && recognize k l .dominant && single k .tonic r) ||
    (decide (side = .right ∧ f = .dominant) &&
      recognize k l .predominant && single k .dominant r) ||
    (decide (side = .left ∧ f = .tonic) && recognize k l .tonic && recognize k r .dominant)

theorem recognize_iff (k : SpelledPitch) (t : MusicTree Triad) (f : Region) :
    recognize k t f = true ↔ Derives k f t := by
  induction t generalizing f with
  | event c =>
    simp only [recognize, decide_eq_true_eq]
    exact ⟨Derives.terminal, fun h ↦ h.head_realizes⟩
  | join side l r il ir =>
    simp only [recognize, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, il, ir, single_iff]
    constructor
    · rintro (((⟨hl, hr⟩ | ⟨⟨⟨rfl, rfl⟩, hl⟩, c, rfl, hc⟩) |
        ⟨⟨⟨rfl, rfl⟩, hl⟩, c, rfl, hc⟩) | ⟨⟨⟨rfl, rfl⟩, hl⟩, hr⟩)
      · exact .prolong side hl hr
      · exact .resolve hl hc
      · exact .prepare hl hc
      · exact .depart hl hr
    · intro h
      cases h with
      | prolong _ hl hr => exact .inl (.inl (.inl ⟨hl, hr⟩))
      | resolve hl hc => exact .inl (.inl (.inr ⟨⟨⟨rfl, rfl⟩, hl⟩, _, rfl, hc⟩))
      | prepare hl hc => exact .inl (.inr ⟨⟨⟨rfl, rfl⟩, hl⟩, _, rfl, hc⟩)
      | depart hl hr => exact .inr ⟨⟨⟨rfl, rfl⟩, hl⟩, hr⟩

def triadVoice (part : Triad → SpelledPitch) (cs : List Triad) (d : Duration) : Voice :=
  ⟨cs.map fun c ↦ .note (part c) d⟩

def triadScore (cs : List Triad) (d : Duration) : Score :=
  ⟨[triadVoice Triad.soprano cs d, triadVoice Triad.middle cs d, triadVoice Triad.bass cs d]⟩

private theorem simultaneous_injective (xs ys : List Triad) (d : Duration)
    (hs : triadVoice Triad.soprano xs d = triadVoice Triad.soprano ys d)
    (hm : triadVoice Triad.middle xs d = triadVoice Triad.middle ys d)
    (hb : triadVoice Triad.bass xs d = triadVoice Triad.bass ys d) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [triadVoice]
  | cons x xs ih =>
    cases ys with
    | nil => simp [triadVoice] at hs
    | cons y ys =>
      rcases x with ⟨b, m, s⟩
      rcases y with ⟨b', m', s'⟩
      simp [triadVoice] at hs hm hb
      have tail := ih ys (congrArg Voice.mk hs.2) (congrArg Voice.mk hm.2) (congrArg Voice.mk hb.2)
      simp [hs.1, hm.1, hb.1, tail]

theorem triadScore_injective (d : Duration) : Function.Injective (fun cs ↦ triadScore cs d) := by
  intro xs ys h
  simp only [triadScore, Score.mk.injEq, List.cons.injEq] at h
  exact simultaneous_injective xs ys d h.1 h.2.1 h.2.2.1

def checkScore (k : SpelledPitch) (t : MusicTree Triad) (d : Duration) (s : Score) : Bool :=
  decide (0 < d) && recognize k t .tonic && decide (triadScore t.surface d = s)

theorem checkScore_iff (k : SpelledPitch) (t : MusicTree Triad) (d : Duration) (xs : List Triad) :
    checkScore k t d (triadScore xs d) = true ↔
      (0 < d ∧ Derives k .tonic t) ∧ t.surface = xs := by
  simp only [checkScore, Bool.and_eq_true, decide_eq_true_eq, recognize_iff,
    (triadScore_injective d).eq_iff]

open Examples in
theorem cadence_examples :
    let t : MusicTree Triad := .join .right (.join .right (.event chordIV) (.event chordV))
      (.event chordI)
    checkScore cMajor t 1 (triadScore [chordIV, chordV, chordI] 1) = true ∧
    checkScore cMajor t 1 (triadScore [chordIV, chordI, chordV] 1) = false ∧
    recognize cMajor (.join .right (.event chordIV) (.event chordI)) .tonic = false := by
  decide +kernel

end Musiclib.Syntax.Functional
