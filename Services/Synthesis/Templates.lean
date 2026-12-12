import Syntax.Counterpoint.Fugue
import Syntax.Jazz
import Math.Global.Indian
import Services.IO.ScoreData

/-! # 三种整谱证书

每份证书附提交的 `Score` 本体。规则逐项重建需要的声部、休止、音高和时值并作相等性检查。
-/

namespace Musiclib.Synthesis.Templates
open Musiclib.Core Musiclib.Syntax Musiclib.Global.Indian

structure CertifiedScore (rule : Score → Prop) where
  score : Score
  valid : rule score

/-- MIDI 键按升号拼写，保留八度。-/
def pitch (k : ℕ) : SpelledPitch :=
  let letter : Letter := match k % 12 with
    | 0 | 1 => .C | 2 | 3 => .D | 4 => .E | 5 | 6 => .F
    | 7 | 8 => .G | 9 | 10 => .A | _ => .B
  ⟨letter, (k % 12 : ℕ) - letter.semitones, (k / 12 : ℕ) - (1 : ℤ)⟩

def note (k : ℕ) : Event := .note (pitch k) 1

/-- 固定 C 大调三音主题，答题与对题由同一呈示规则核验。-/
abbrev fugue (kind : Fugue.Answer) (counter : List ℕ) (s : Score) :=
  (∀ k ∈ counter, 48 ≤ k ∧ k ≤ 72) ∧ counter.Nodup ∧
  (∀ pair ∈ counter.zip (Fugue.answer 0 kind Fugue.theme),
    (pitch pair.1).chromatic < pair.2.1.chromatic) ∧
  Fugue.Accepts Fugue.strict ⟨0,Fugue.theme,kind,counter.map fun k ↦ (pitch k,1)⟩ s

/-- 三个两声部导音和弦，每声部每拍同时发音。-/
def jazzScore (rows : List (ℕ × ℕ)) : Score :=
  ⟨[⟨rows.map fun p ↦ note p.1⟩,⟨rows.map fun p ↦ note p.2⟩]⟩

abbrev jazz (tonic : ℕ) (rows : List (ℕ × ℕ)) (s : Score) :=
  tonic < 12 ∧ rows.length = 3 ∧ s = jazzScore rows ∧
  (∀ p ∈ (Jazz.bridge tonic).zip rows,
    Jazz.accepts Jazz.shell p.1 [p.2.1,p.2.2] = true ∧ 48 ≤ p.2.1 ∧ p.2.2 ≤ 76) ∧
  ∀ p ∈ rows.zip rows.tail,
    ((p.1.1 : ℤ) - p.2.1).natAbs ≤ 2 ∧ ((p.1.2 : ℤ) - p.2.2).natAbs ≤ 2

def tihaiScore (gap : ℕ) (phrase : List ℕ) : Score :=
  let phrase' := phrase.map note
  let rests := if gap = 0 then [] else [Event.rest gap]
  ⟨[⟨phrase' ++ rests ++ phrase' ++ rests ++ phrase'⟩]⟩

/-- 最后一音的起拍为第 N+1 拍。每音一拍，两次间隔相同，允许零间隔。-/
abbrev tihai (period gap : ℕ) (phrase : List ℕ) (s : Score) :=
  0 < period ∧ NextSam period phrase.length gap ∧
  (∀ k ∈ phrase, k ∈ [60,62,64,67]) ∧
  (∀ pair ∈ phrase.zip phrase.tail, pair.1 ≠ pair.2) ∧ s = tihaiScore gap phrase

end Musiclib.Synthesis.Templates
