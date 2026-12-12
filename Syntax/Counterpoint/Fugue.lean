import Syntax.RuleSet

/-! # 可逆对位、主题变奏和赋格呈示

转位规则以每个纵切面的前后音和强弱拍判断经过音。呈示部模板是两个声部的
主题、答题与同步固定对题。密接和应另以非空时段的严格交叠表示。
-/

namespace Musiclib.Syntax.Fugue
open Musiclib.Core

structure Motion where
  before : ℤ
  now : ℤ
  after : ℤ

def Motion.raise (p : Motion) (k : ℤ) : Motion := ⟨p.before+k,p.now+k,p.after+k⟩

abbrev Stationary (p : Motion) := p.before = p.now ∧ p.after = p.now
abbrev Passing (p : Motion) :=
  (p.now - p.before ∈ [1,2] ∧ p.after - p.now ∈ [1,2]) ∨
  (p.before - p.now ∈ [1,2] ∧ p.now - p.after ∈ [1,2])

structure Column where
  low : Motion
  high : Motion
  weak : Bool

abbrev span (x : Column) := x.high.now - x.low.now
abbrev Treated (x : Column) := x.weak = true ∧
  ((Stationary x.low ∧ Passing x.high) ∨ (Stationary x.high ∧ Passing x.low))

/-- 八度、大十度、纯十二度的半音数。-/
inductive Inversion where | octave | tenth | twelfth

def Inversion.size : Inversion → ℤ | .octave => 12 | .tenth => 16 | .twelfth => 19

def swap (k : Inversion) (x : Column) : Column := ⟨x.high,x.low.raise k.size,x.weak⟩

def tau (k : Inversion) (xs : List Column) := xs.map (swap k)

theorem inverted_span (k : Inversion) (x : Column) : span (swap k x) = k.size - span x := by
  simp only [span, swap, Motion.raise]; omega

theorem treated_swap (k : Inversion) (x : Column) : Treated (swap k x) ↔ Treated x := by
  simp only [Treated, Stationary, Passing, swap, Motion.raise, add_left_inj,
    add_sub_add_right_eq_sub]
  exact and_congr_right fun _ ↦ or_comm

structure InvertibleRuleSet where
  other : List Column → Prop

abbrev Legal (k : Inversion) (x : Column) := 0 ≤ span x ∧ span x ≤ k.size ∧
  (span x % 12 ∈ [1,2,5,6,10,11] → Treated x)

abbrev Valid (R : InvertibleRuleSet) (k : Inversion) (xs : List Column) :=
  R.other xs ∧ ∀ x ∈ xs, Legal k x

abbrev Invertible (R : InvertibleRuleSet) (k : Inversion) (xs : List Column) :=
  Valid R k xs ∧ Valid R k (tau k xs)

/-- 先验合规且其他规则在交换后保持，新增的唯一限制落在原来的纯五度上。-/
theorem octave_invertible_iff (R : InvertibleRuleSet) (xs : List Column)
    (h : Valid R .octave xs) (stable : R.other xs → R.other (tau .octave xs)) :
    Invertible R .octave xs ↔ ∀ x ∈ xs, span x = 7 → Treated x := by
  constructor
  · intro H x hx h₇
    have v := H.2.2 (swap .octave x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact (treated_swap _ _).mp (v.2.2 (by rw [inverted_span,h₇]; decide))
  · intro H
    refine ⟨h,stable h.1,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have a := h.2 x hx
    obtain ⟨lo,hi,dissonance⟩ := a
    change span x ≤ 12 at hi
    rw [Legal, inverted_span, Inversion.size, treated_swap]
    refine ⟨by omega, by omega, fun hD ↦ ?_⟩
    by_cases h₇ : span x = 7
    · exact H x hx h₇
    · apply dissonance
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD ⊢
      omega

theorem complementary_iff (R : InvertibleRuleSet) (k : Inversion) (xs : List Column)
    (h : Valid R k xs) : Invertible R k xs ↔
    R.other (tau k xs) ∧ ∀ x ∈ xs, (k.size - span x) % 12 ∈ [1,2,5,6,10,11] → Treated x := by
  constructor
  · intro both
    refine ⟨both.2.1, ?_⟩
    intro x hx dissonant
    have legal := both.2.2 (swap k x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [Legal, inverted_span, treated_swap] at legal
    exact legal.2.2 dissonant
  · rintro ⟨other, treatment⟩
    refine ⟨h, other, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨lo,hi,_⟩ := h.2 x hx
    rw [Legal, inverted_span, treated_swap]
    exact ⟨by omega, by omega, treatment x hx⟩

def nonemptyRule : InvertibleRuleSet := ⟨fun xs ↦ xs.length > 0⟩

private def fifth (weak : Bool) : Column := ⟨⟨60,60,60⟩,⟨65,67,69⟩,weak⟩

private def held (n : ℤ) : Column := ⟨⟨60,60,60⟩,⟨n,n,n⟩,false⟩

theorem held_complements :
    Legal .tenth (held 63) ∧ ¬ Legal .tenth (swap .tenth (held 63)) ∧
    Legal .twelfth (held 69) ∧ ¬ Legal .twelfth (swap .twelfth (held 69)) ∧
    Legal .twelfth (swap .twelfth (held 63)) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem fifth_examples : Invertible nonemptyRule .octave [fifth true] ∧
    Valid nonemptyRule .octave [fifth false] ∧ ¬ Invertible nonemptyRule .octave [fifth false] := by
  have direct (w : Bool) : Valid nonemptyRule .octave [fifth w] := by
    refine ⟨by exact Nat.zero_lt_succ 0,fun c hc ↦ ?_⟩
    rw [List.mem_singleton] at hc
    subst c
    exact ⟨by decide +revert,by decide +revert,
      fun h ↦ False.elim ((by decide : ¬ (7:ℤ) ∈ [1,2,5,6,10,11]) h)⟩
  have test (w : Bool) := octave_invertible_iff nonemptyRule _ (direct w)
    (fun _ ↦ Nat.zero_lt_succ 0)
  rw [test true, test false]
  refine ⟨?_,direct false,fun h ↦ Bool.false_ne_true (h _ (List.mem_singleton_self _) rfl).1⟩
  intro c hc _
  rw [List.mem_singleton] at hc
  subst c
  exact ⟨rfl,Or.inl ⟨⟨rfl,rfl⟩,Or.inl ⟨by decide,by decide⟩⟩⟩

def sameDirection (x y : Column) : Prop :=
  0 < (y.low.now - x.low.now) * (y.high.now - x.high.now)

abbrev parallel (x y : Column) : Prop :=
  sameDirection x y ∧ span x % 12 ∈ [0,7] ∧ span x % 12 = span y % 12

theorem parallel_after (k : Inversion) (x y : Column) :
    parallel (swap k x) (swap k y) ↔ sameDirection x y ∧
    (k.size - span x) % 12 ∈ [0,7] ∧ (k.size - span x) % 12 = (k.size - span y) % 12 := by
  have h : sameDirection (swap k x) (swap k y) ↔ sameDirection x y := by
    simp only [sameDirection, swap, Motion.raise, add_sub_add_right_eq_sub]
    rw [mul_comm]
  rw [parallel, h, inverted_span, inverted_span]

private def sixthAt (p : ℤ) : Column := ⟨⟨p,p,p⟩,⟨p+9,p+9,p+9⟩,false⟩

theorem sixths_to_fifths :
    let x := sixthAt 60
    let y := sixthAt 62
    Legal .tenth x ∧ Legal .tenth y ∧ Legal .tenth (swap .tenth x) ∧
    Legal .tenth (swap .tenth y) ∧ ¬ parallel x y ∧ parallel (swap .tenth x) (swap .tenth y) := by
  dsimp only
  unfold parallel sameDirection
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

abbrev Subject := List (SpelledPitch × Duration)

def realize (s : Subject) : Voice := ⟨s.map fun p ↦ .note p.1 p.2⟩

def remapPitch (f : SpelledPitch → SpelledPitch) (s : Subject) : Subject :=
  s.map fun p ↦ (f p.1,p.2)

inductive Answer where | real | tonal
  deriving DecidableEq

/-- 守调答题把主题的属音上移纯四度，其余音上移纯五度。-/
def response (tonic : PitchClass12) (a : Answer) (p : SpelledPitch) :=
  let i : Interval := if a = .tonal ∧ p.pitchClass = tonic + 7 then ⟨3,5⟩ else ⟨4,7⟩
  i.applyTo p

def answer (tonic : PitchClass12) (a : Answer) := remapPitch (response tonic a)

theorem real_exact (t : PitchClass12) (p : SpelledPitch) :
    Interval.between p (response t .real p) = ⟨4,7⟩ := by simp [response]

theorem dominant_adjusted {t : PitchClass12} {p : SpelledPitch} (h : p.pitchClass = t+7) :
    Interval.between p (response t .tonal p) = ⟨3,5⟩ := by simp [response,h]

def invert (axis : SpelledPitch) := remapPitch fun p ↦ SpelledPitch.ofCoordinates
  (2*axis.diatonic - p.diatonic) (2*axis.chromatic - p.chromatic)

def retrograde (s : Subject) := s.reverse

def scaleTime (factor : Duration) (s : Subject) : Subject := s.map fun p ↦ (p.1, factor*p.2)

def augment := scaleTime 2
def diminish := scaleTime (NNRat.divNat 1 2)

abbrev Stretto (s : Subject) (v w : ℕ) (start entry : Duration) :=
  v ≠ w ∧ start < entry ∧ entry < start + Voice.elapsed (realize s).events

structure Entry where
  voice : ℕ
  offset : ℕ

def Entry.events (e : Entry) (score : Score) : List Event :=
  (score.voices[e.voice]?.map Voice.events).getD []

def Entry.onset (e : Entry) (score : Score) :=
  Voice.elapsed ((e.events score).take e.offset)

abbrev Entry.matches (e : Entry) (score : Score) (s : Subject) :=
  e.voice < score.voices.length ∧ e.offset < (e.events score).length ∧
  ((e.events score).drop e.offset).take s.length = (realize s).events

structure StrettoCertificate where
  subject : Entry
  reply : Entry

abbrev StrettoCertificate.Valid (cert : StrettoCertificate) (score : Score) (s : Subject)
    (tonic : PitchClass12) (kind : Answer) :=
  s ≠ [] ∧ (∀ p ∈ s, 0 < p.2) ∧ cert.subject.matches score s ∧
  cert.reply.matches score (answer tonic kind s) ∧
  Stretto s cert.subject.voice cert.reply.voice (cert.subject.onset score) (cert.reply.onset score)

theorem StrettoCertificate.overlap {cert : StrettoCertificate} {score : Score} {s : Subject}
    {tonic : PitchClass12} {kind : Answer} (h : cert.Valid score s tonic kind) :
    cert.subject.voice ≠ cert.reply.voice ∧ cert.subject.onset score < cert.reply.onset score ∧
    cert.reply.onset score < Voice.elapsed
      (((cert.subject.events score).take cert.subject.offset) ++ (realize s).events) := by
  rw [Voice.elapsed_append]
  exact h.2.2.2.2

structure Exposition where
  tonic : PitchClass12
  subject : Subject
  kind : Answer
  countersubject : Subject

def Exposition.score (e : Exposition) : Score :=
  let s := (realize e.subject).events
  let c := (realize e.countersubject).events
  let a := (realize (answer e.tonic e.kind e.subject)).events
  ⟨[⟨s ++ c⟩,⟨.rest (Voice.elapsed s) :: a⟩]⟩

structure FugueRuleSet where
  consonances : List ℕ
  minNotes : ℕ

def strict : FugueRuleSet := ⟨[0,3,4,7,8,9],3⟩

/-- 核对全谱、答题进入时间、固定对题与答题的逐音等时和垂直音程。-/
abbrev Accepts (R : FugueRuleSet) (e : Exposition) (s : Score) :=
  s = e.score ∧ 0 < e.subject.length ∧ R.minNotes ≤ e.subject.length ∧
  (∀ p ∈ e.subject, 0 < p.2) ∧
  (e.subject.head?.map fun p ↦ p.1.pitchClass) = some e.tonic ∧
  (∃ p ∈ e.subject, p.1.pitchClass = e.tonic + 7) ∧
  e.countersubject.map Prod.snd = e.subject.map Prod.snd ∧
  ∀ pair ∈ e.countersubject.zip (answer e.tonic e.kind e.subject),
    (pair.1.1.chromatic - pair.2.1.chromatic).natAbs % 12 ∈ R.consonances

def theme : Subject := [(⟨.C,0,4⟩,1),(⟨.E,0,4⟩,1),(⟨.G,0,4⟩,1)]

def model : Exposition := ⟨0,theme,.tonal,[(⟨.E,0,4⟩,1),(⟨.G,0,4⟩,1),(⟨.A,0,4⟩,1)]⟩

theorem model_valid : Accepts strict model model.score ∧ Stretto theme 0 1 0 2 ∧
    ¬ Stretto theme 0 1 0 3 := by decide +kernel

def strettoScore (delay : Duration) (kind : Answer) : Score :=
  ⟨[⟨.rest 1 :: (realize theme).events⟩,
    ⟨.rest delay :: (realize (answer 0 kind theme)).events⟩]⟩

def entries : StrettoCertificate := ⟨⟨0,1⟩, ⟨1,1⟩⟩

theorem stretto_examples :
    entries.Valid (strettoScore 3 .tonal) theme 0 .tonal ∧
    ¬ entries.Valid (strettoScore 1 .tonal) theme 0 .tonal ∧
    ¬ entries.Valid (strettoScore 4 .tonal) theme 0 .tonal ∧
    ¬ entries.Valid (strettoScore 3 .real) theme 0 .tonal ∧
    ¬ ({ entries with reply := ⟨1,0⟩ } : StrettoCertificate).Valid
      (strettoScore 3 .tonal) theme 0 .tonal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Musiclib.Syntax.Fugue
