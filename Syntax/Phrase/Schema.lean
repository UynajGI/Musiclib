import Syntax.Phrase.Melody

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

inductive Schema where
  | prinner | meyer | romanesca | fonte | monte | ponte
  deriving DecidableEq, Repr

namespace Schema

abbrev Degree := ℤ × ℤ

structure Stage where
  melody : List Degree
  bass : Degree
  deriving DecidableEq

private def one : Degree := (0,0)
private def raisedOne : Degree := (0,1)
private def two : Degree := (1,2)
private def three : Degree := (2,4)
private def four : Degree := (3,5)
private def raisedFour : Degree := (3,6)
private def five : Degree := (4,7)
private def six : Degree := (5,9)
private def flatSeven : Degree := (6,10)
private def seven : Degree := (6,11)

def stages : Schema → List Stage
  | .prinner => [⟨[six],four⟩, ⟨[five],three⟩, ⟨[four],two⟩, ⟨[three],one⟩]
  | .meyer => [⟨[one],one⟩, ⟨[seven],two⟩, ⟨[four],seven⟩, ⟨[three],one⟩]
  | .romanesca => [⟨[one],one⟩, ⟨[five],seven⟩, ⟨[one],six⟩, ⟨[one],three⟩]
  | .fonte => [⟨[five],raisedOne⟩, ⟨[four],two⟩, ⟨[four],seven⟩, ⟨[three],one⟩]
  | .monte => [⟨[one,flatSeven],three⟩, ⟨[six],four⟩, ⟨[two,one],raisedFour⟩, ⟨[seven],five⟩]
  | .ponte => [⟨[five,seven,two],five⟩]

def fit (tonic : SpelledPitch) : List Stage → List Event → List Event → Bool
  | [], us, bs => us.isEmpty && bs.isEmpty
  | stage :: rest, us, .note b d :: bs =>
    let part : Voice := ⟨us.take stage.melody.length⟩
    let ps := pitches part
    span part == d && relative tonic b == stage.bass &&
      ps.map (relative tonic) == stage.melody && ps.all (b.chromatic < ·.chromatic) &&
      fit tonic rest (us.drop stage.melody.length) bs
  | _ :: _, _, _ => false

theorem fit_elapsed (tonic : SpelledPitch) (plan : List Stage) (us bs : List Event)
    (h : fit tonic plan us bs = true) : Voice.elapsed us = Voice.elapsed bs := by
  induction plan generalizing us bs with
  | nil =>
    cases us <;> cases bs <;> simp_all [fit]
  | cons s ss ih =>
    cases bs with
    | nil => simp [fit] at h
    | cons b bs =>
      cases b with
      | rest d => simp [fit] at h
      | note p d =>
        simp only [fit, Bool.and_eq_true, beq_iff_eq] at h
        have hd : Voice.elapsed (us.take s.melody.length) = d := h.1.1.1.1
        have hs := ih _ _ h.2
        have ht := Voice.elapsed_append (us.take s.melody.length) (us.drop s.melody.length)
        rw [List.take_append_drop, hd, hs] at ht
        simpa [Voice.elapsed, Event.duration] using ht

def accepts (kind : Schema) (tonic : SpelledPitch) (s : Score) : Bool :=
  match s.voices with
  | [upper, bass] => sounded upper && sounded bass &&
      (fit tonic kind.stages upper.events bass.events ||
       (kind == .ponte && fit tonic [⟨[five],five⟩, ⟨[seven],five⟩, ⟨[two],five⟩]
          upper.events bass.events))
  | _ => false

def identify (tonic : SpelledPitch) (s : Score) : List Schema :=
  [prinner, meyer, romanesca, fonte, monte, ponte].filter fun kind ↦ kind.accepts tonic s

theorem synchronised {kind : Schema} {tonic : SpelledPitch} {upper bass : Voice}
    (h : kind.accepts tonic ⟨[upper,bass]⟩ = true) : span upper = span bass := by
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · exact fit_elapsed _ _ _ _ h
  · exact fit_elapsed _ _ _ _ h.2

section
private def c : SpelledPitch := ⟨.C,0,4⟩
private def line (xs : List (Letter × ℤ)) (oct : ℤ) : Voice :=
  ⟨xs.map fun x ↦ .note ⟨x.1,x.2,oct⟩ 1⟩

private def prinnerScore : Score := ⟨[
  line [(.A,0),(.G,0),(.F,0),(.E,0)] 4, line [(.F,0),(.E,0),(.D,0),(.C,0)] 3]⟩
private def meyerScore : Score := ⟨[
  ⟨[.note ⟨.C,0,5⟩ 1, .note ⟨.B,0,4⟩ 1, .note ⟨.F,0,5⟩ 1, .note ⟨.E,0,5⟩ 1]⟩,
  ⟨[.note ⟨.C,0,3⟩ 1, .note ⟨.D,0,3⟩ 1, .note ⟨.B,0,2⟩ 1, .note ⟨.C,0,3⟩ 1]⟩]⟩
private def romanescaScore : Score := ⟨[
  line [(.C,0),(.G,0),(.C,0),(.C,0)] 5,
  ⟨[.note ⟨.C,0,4⟩ 1, .note ⟨.B,0,3⟩ 1, .note ⟨.A,0,3⟩ 1, .note ⟨.E,0,3⟩ 1]⟩]⟩
private def fonteScore (acc : ℤ) : Score := ⟨[
  line [(.G,0),(.F,0),(.F,0),(.E,0)] 4,
  ⟨[.note ⟨.C,acc,3⟩ 1, .note ⟨.D,0,3⟩ 1, .note ⟨.B,0,2⟩ 1, .note ⟨.C,0,3⟩ 1]⟩]⟩
private def monteScore (a b : Duration) : Score := ⟨[
  ⟨[.note ⟨.C,0,5⟩ 1, .note ⟨.B,-1,4⟩ 1, .note ⟨.A,0,4⟩ 1,
    .note ⟨.D,0,5⟩ 1, .note ⟨.C,0,5⟩ 1, .note ⟨.B,0,4⟩ 1]⟩,
  ⟨[.note ⟨.E,0,3⟩ a, .note ⟨.F,0,3⟩ b, .note ⟨.F,1,3⟩ 2, .note ⟨.G,0,3⟩ 1]⟩]⟩
private def ponteScore : Score := ⟨[
  ⟨[.note ⟨.G,0,4⟩ 1, .note ⟨.B,0,4⟩ 1, .note ⟨.D,0,5⟩ 1]⟩, ⟨[.note ⟨.G,0,3⟩ 3]⟩]⟩

example : identify c prinnerScore = [.prinner] := by decide +kernel
example : meyer.accepts c meyerScore = true ∧ romanesca.accepts c romanescaScore = true := by
  decide +kernel
example : fonte.accepts c (fonteScore 1) = true ∧ fonte.accepts c (fonteScore 0) = false := by
  decide +kernel
example : monte.accepts c (monteScore 2 1) = true ∧ monte.accepts c (monteScore 1 2) = false := by
  decide +kernel
example : ponte.accepts c ponteScore = true ∧ ponte.accepts ⟨.F,0,4⟩ ponteScore = false := by
  decide +kernel
end

end Schema
end Musiclib.Syntax.Phrase
