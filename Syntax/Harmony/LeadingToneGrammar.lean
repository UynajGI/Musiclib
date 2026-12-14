import Syntax.Language

namespace Musiclib.Syntax.Functional.LeadingToneGrammar

open Musiclib.Core
open Musiclib.Syntax.Functional

/-!
The existing grammar selects I, IV and V as terminals. The source inventory cites Hutchinson for
scale and triad terminology, and Rohrmeier §§3.2.1, 3.3.2 for regional productions. This module
adds the plan's explicit vii°-as-dominant model assumption. It covers only a root-position triad:
letter spelling, leading-tone semitone, minor third and diminished fifth are checked separately.
-/

inductive License where
  | closed
  | leadingTone
  deriving DecidableEq, Repr

/-- A root-position diminished triad on the major-key leading tone. -/
def LeadingToneRealizes (key : SpelledPitch) (c : Triad) : Prop :=
  (Interval.between key c.bass).diatonic % 7 = 6 ∧
  c.bass.pitchClass = key.pitchClass + (11 : PitchClass12) ∧
  Interval.between c.bass c.middle = ⟨2, 3⟩ ∧
  Interval.between c.bass c.soprano = ⟨4, 6⟩

instance (key : SpelledPitch) (c : Triad) : Decidable (LeadingToneRealizes key c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def dominantTerminal (license : License) (key : SpelledPitch) (c : Triad) : Prop :=
  match license with
  | .closed => Realizes key .dominant c
  | .leadingTone => Realizes key .dominant c ∨ LeadingToneRealizes key c

instance (license : License) (key : SpelledPitch) (c : Triad) :
    Decidable (dominantTerminal license key c) := by
  cases license <;> dsimp [dominantTerminal] <;> infer_instance

def terminalRealizes (license : License) (key : SpelledPitch) (f : Region) (c : Triad) : Prop :=
  match f with
  | .tonic => Realizes key .tonic c
  | .predominant => Realizes key .predominant c
  | .dominant => dominantTerminal license key c

instance (license : License) (key : SpelledPitch) (f : Region) (c : Triad) :
    Decidable (terminalRealizes license key f c) := by
  cases f <;> dsimp [terminalRealizes] <;> infer_instance

/-- The ordinary regional productions with a licensed dominant terminal. -/
inductive Derives (license : License) (key : SpelledPitch) : Region → MusicTree Triad → Prop where
  | terminal {f : Region} {c : Triad} :
      terminalRealizes license key f c → Derives license key f (.event c)
  | resolve {d : MusicTree Triad} {t : Triad} :
      Derives license key .dominant d → Realizes key .tonic t →
      Derives license key .tonic (.join .right d (.event t))
  | prepare {s : MusicTree Triad} {d : Triad} :
      Derives license key .predominant s → dominantTerminal license key d →
      Derives license key .dominant (.join .right s (.event d))
  | depart {t d : MusicTree Triad} :
      Derives license key .tonic t → Derives license key .dominant d →
      Derives license key .tonic (.join .left t d)
  | prolong {f : Region} (side : HeadSide) {l r : MusicTree Triad} :
      Derives license key f l → Derives license key f r →
      Derives license key f (.join side l r)

theorem Derives.head_terminal {license : License} {key : SpelledPitch} {f : Region}
    {t : MusicTree Triad} (h : Derives license key f t) :
    terminalRealizes license key f t.head := by
  induction h with
  | terminal hc => exact hc
  | resolve _ ht _ => exact ht
  | prepare _ hd _ => exact hd
  | depart _ _ ht _ => exact ht
  | prolong side _ _ hl hr => cases side <;> assumption

private def single (license : License) (key : SpelledPitch) (f : Region) : MusicTree Triad → Bool
  | .event c => decide (terminalRealizes license key f c)
  | .join _ _ _ => false

private theorem single_iff (license : License) (key : SpelledPitch) (f : Region)
    (t : MusicTree Triad) :
    single license key f t = true ↔ ∃ c, t = .event c ∧ terminalRealizes license key f c := by
  cases t <;> simp [single]

def recognize (license : License) (key : SpelledPitch) : MusicTree Triad → Region → Bool
  | .event c, f => decide (terminalRealizes license key f c)
  | .join side l r, f =>
    (recognize license key l f && recognize license key r f) ||
    (decide (side = .right ∧ f = .tonic) && recognize license key l .dominant &&
      single license key .tonic r) ||
    (decide (side = .right ∧ f = .dominant) && recognize license key l .predominant &&
      single license key .dominant r) ||
    (decide (side = .left ∧ f = .tonic) && recognize license key l .tonic &&
      recognize license key r .dominant)

theorem recognize_iff (license : License) (key : SpelledPitch) (t : MusicTree Triad) (f : Region) :
    recognize license key t f = true ↔ Derives license key f t := by
  induction t generalizing f with
  | event c =>
    simp only [recognize, decide_eq_true_eq]
    exact ⟨Derives.terminal, fun h ↦ h.head_terminal⟩
  | join side l r il ir =>
    simp only [recognize, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, il, ir,
      single_iff]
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
      | resolve hl hc =>
        exact .inl (.inl (.inr ⟨⟨⟨rfl, rfl⟩, hl⟩, _, rfl, hc⟩))
      | prepare hl hc =>
        exact .inl (.inr ⟨⟨⟨rfl, rfl⟩, hl⟩, _, rfl, hc⟩)
      | depart hl hr => exact .inr ⟨⟨⟨rfl, rfl⟩, hl⟩, hr⟩

abbrev Analysis := MusicTree Triad

abbrev Generated (license : License) (key : SpelledPitch) (f : Region) (xs : List Triad) :=
  ∃ t : Analysis, t.surface = xs ∧ Derives license key f t

abbrev Predominants (key : SpelledPitch) (xs : List Triad) :=
  ∀ c ∈ xs, Realizes key .predominant c

abbrev HasTonic (key : SpelledPitch) (xs : List Triad) :=
  ∃ c ∈ xs, Realizes key .tonic c

inductive Blocks (license : License) (key : SpelledPitch) : List Triad → Prop where
  | nil : Blocks license key []
  | tonic {t tail} : Realizes key .tonic t → Blocks license key tail →
      Blocks license key (t :: tail)
  | cadence {pre d tail} : Predominants key pre → dominantTerminal license key d →
      Blocks license key tail → Blocks license key (pre ++ d :: tail)

theorem Blocks.append {license : License} {key : SpelledPitch} {xs ys : List Triad}
    (h : Blocks license key xs) (hNext : Blocks license key ys) :
    Blocks license key (xs ++ ys) := by
  induction h with
  | nil => exact hNext
  | tonic ht _ ih => exact .tonic ht ih
  | cadence hp hd _ ih => rw [List.append_assoc, List.cons_append]; exact .cadence hp hd ih

private theorem excludes_tonic {license : License} {key : SpelledPitch} {c : Triad}
    (h : Realizes key .predominant c ∨ dominantTerminal license key c) :
    ¬ Realizes key .tonic c := by
  intro ht
  have a := ht.1
  rcases h with h | h
  · have b := h.1
    simp [Region.rootOffset] at a b
    omega
  · cases license with
    | closed =>
      have b := h.1
      simp [Region.rootOffset] at a b
      omega
    | leadingTone =>
      rcases h with h | h
      · have b := h.1
        simp [Region.rootOffset] at a b
        omega
      · have b := h.1
        simp [Region.rootOffset] at a b
        omega

private theorem word_of_tree {license : License} {key : SpelledPitch} {f : Region}
    {t : Analysis} (h : Derives license key f t) :
    match f with
    | .predominant => Predominants key t.surface
    | .dominant => Blocks license key t.surface ∧ ¬ HasTonic key t.surface
    | .tonic => Blocks license key t.surface := by
  induction h with
  | @terminal f c hc =>
    cases f with
    | tonic => exact .tonic hc .nil
    | predominant =>
      change Realizes key .predominant c at hc
      intro x hx
      rcases List.mem_singleton.mp hx with rfl
      exact hc
    | dominant =>
      refine ⟨.cadence (pre := []) (by intro x hx; cases hx) hc .nil, ?_⟩
      simpa [HasTonic, MusicTree.surface] using excludes_tonic (license := license) (Or.inr hc)
  | resolve _ ht ih => exact Blocks.append ih.1 (.tonic ht .nil)
  | prepare _ hd ih =>
    refine ⟨Blocks.cadence ih hd .nil, ?_⟩
    rintro ⟨c, hc, ht⟩
    rw [MusicTree.surface, MusicTree.surface, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact excludes_tonic (license := license) (Or.inl (ih c hc)) ht
    · exact excludes_tonic (license := license) (Or.inr hd) ht
  | depart _ _ it idom => exact Blocks.append it idom.1
  | @prolong f side l r _ _ il ir =>
    cases f with
    | tonic => exact Blocks.append il ir
    | predominant =>
      intro c hc
      exact (List.mem_append.mp hc).elim (il c) (ir c)
    | dominant =>
      refine ⟨Blocks.append il.1 ir.1, ?_⟩
      rintro ⟨c, hc, ht⟩
      exact (List.mem_append.mp hc).elim (fun e ↦ il.2 ⟨c, e, ht⟩)
        (fun e ↦ ir.2 ⟨c, e, ht⟩)

private theorem prolong_words {license : License} {key : SpelledPitch} {f : Region}
    {xs ys : List Triad} (a : Generated license key f xs) (b : Generated license key f ys) :
    Generated license key f (xs ++ ys) := by
  obtain ⟨l, rfl, hl⟩ := a
  obtain ⟨r, rfl, hr⟩ := b
  exact ⟨_, rfl, .prolong .left hl hr⟩

theorem predominant_iff {license : License} {key : SpelledPitch} {xs : List Triad} :
    Generated license key .predominant xs ↔ xs ≠ [] ∧ Predominants key xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨List.ne_nil_of_mem t.head_mem_surface, word_of_tree h⟩
  · rintro ⟨ne, h⟩
    induction xs with
    | nil => exact (ne rfl).elim
    | cons c xs ih =>
      have first : Generated license key .predominant [c] :=
        ⟨.event c, rfl, .terminal (by simpa [terminalRealizes] using h c (by simp))⟩
      by_cases e : xs = []
      · rw [e]
        exact first
      · exact prolong_words first (ih e (fun d hd ↦ h d (List.mem_cons_of_mem _ hd)))

private theorem dominant_block {license : License} {key : SpelledPitch} {xs : List Triad}
    {d : Triad} (hp : Predominants key xs) (hd : dominantTerminal license key d) :
    Generated license key .dominant (xs ++ [d]) := by
  by_cases e : xs = []
  · subst xs
    exact ⟨.event d, rfl, .terminal (by simpa [terminalRealizes] using hd)⟩
  obtain ⟨s, rfl, hs⟩ := predominant_iff.mpr ⟨e, hp⟩
  exact ⟨_, rfl, .prepare hs hd⟩

theorem dominant_iff {license : License} {key : SpelledPitch} {xs : List Triad} :
    Generated license key .dominant xs ↔
      xs ≠ [] ∧ Blocks license key xs ∧ ¬ HasTonic key xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨List.ne_nil_of_mem t.head_mem_surface, word_of_tree h⟩
  · rintro ⟨ne, h, nt⟩
    induction h with
    | nil => exact (ne rfl).elim
    | tonic ht _ _ => exact (nt ⟨_, List.mem_cons_self, ht⟩).elim
    | @cadence pre d tail hp hd _ ih =>
      by_cases e : tail = []
      · subst tail
        exact dominant_block hp hd
      have right := ih e (fun ⟨c, hc, ht⟩ ↦ nt ⟨c,
        List.mem_append_right _ (List.mem_cons_of_mem _ hc), ht⟩)
      simpa only [List.append_assoc, List.singleton_append] using
        prolong_words (dominant_block hp hd) right

private theorem extend_tonic {license : License} {key : SpelledPitch} {xs ys : List Triad}
    (h : Blocks license key ys) (ht : Generated license key .tonic xs) :
    Generated license key .tonic (xs ++ ys) := by
  induction h generalizing xs with
  | nil => simpa
  | @tonic t tail hk _ ih =>
    have first : Generated license key .tonic [t] := ⟨.event t, rfl, .terminal hk⟩
    simpa using ih (prolong_words ht first)
  | @cadence pre d tail hp hd _ ih =>
    have left : Generated license key .tonic (xs ++ (pre ++ [d])) := by
      obtain ⟨t, rfl, ht⟩ := ht
      obtain ⟨u, eq, hu⟩ := dominant_block hp hd
      exact ⟨_, by rw [MusicTree.surface, eq], .depart ht hu⟩
    simpa using ih left

private theorem first_tonic {license : License} {key : SpelledPitch} {xs : List Triad}
    (h : Blocks license key xs) (hi : HasTonic key xs) :
    ∃ pre t tail, xs = pre ++ t :: tail ∧
      (pre = [] ∨ Generated license key .dominant pre) ∧
      Realizes key .tonic t ∧ Blocks license key tail := by
  induction h with
  | nil => simp [HasTonic] at hi
  | tonic ht hb _ => exact ⟨[], _, _, rfl, Or.inl rfl, ht, hb⟩
  | @cadence pre d tail hp hd _ ih =>
    have ht : HasTonic key tail := by
      obtain ⟨c, hc, ht⟩ := hi
      rw [List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact (excludes_tonic (license := license) (Or.inl (hp c hc)) ht).elim
      · exact (excludes_tonic (license := license) (Or.inr hd) ht).elim
      · exact ⟨c, hc, ht⟩
    obtain ⟨before, t, rest, rfl, eq, hk, hb⟩ := ih ht
    refine ⟨(pre ++ [d]) ++ before, t, rest, by simp, Or.inr ?_, hk, hb⟩
    rcases eq with rfl | e
    · simpa using dominant_block hp hd
    · exact prolong_words (dominant_block hp hd) e

theorem tonic_iff {license : License} {key : SpelledPitch} {xs : List Triad} :
    Generated license key .tonic xs ↔ Blocks license key xs ∧ HasTonic key xs := by
  constructor
  · rintro ⟨t, rfl, h⟩
    exact ⟨word_of_tree h, t.head, t.head_mem_surface, h.head_terminal⟩
  · rintro ⟨h, hi⟩
    obtain ⟨pre, c, tail, rfl, hp, hc, hb⟩ := first_tonic h hi
    have base : Generated license key .tonic (pre ++ [c]) := by
      rcases hp with rfl | ⟨d, rfl, hd⟩
      · exact ⟨.event c, rfl, .terminal hc⟩
      · exact ⟨_, rfl, .resolve hd hc⟩
    simpa using extend_tonic hb base

theorem parses_iff (license : License) (key : SpelledPitch) (xs : List Triad) :
    Generated license key .tonic xs ↔ Blocks license key xs ∧ HasTonic key xs :=
  tonic_iff

theorem closed_terminal_iff (key : SpelledPitch) (f : Region) (c : Triad) :
    terminalRealizes .closed key f c ↔ Realizes key f c := by
  cases f <;> rfl

theorem closed_derives_iff {key : SpelledPitch} {f : Region} {t : MusicTree Triad} :
    Derives .closed key f t ↔ Functional.Derives key f t := by
  constructor
  · intro h
    induction h with
    | terminal h => exact .terminal (closed_terminal_iff _ _ _ |>.mp h)
    | resolve hd ht ih => exact .resolve ih ht
    | prepare hs hd ih => exact .prepare ih hd
    | depart ht hd iht ihd => exact .depart iht ihd
    | prolong side hl hr ihl ihr => exact .prolong side ihl ihr
  · intro h
    induction h with
    | terminal h => exact .terminal (closed_terminal_iff _ _ _ |>.mpr h)
    | resolve hd ht ih => exact .resolve ih ht
    | prepare hs hd ih => exact .prepare ih hd
    | depart ht hd iht ihd => exact .depart iht ihd
    | prolong side hl hr ihl ihr => exact .prolong side ihl ihr

theorem closed_generated_iff {key : SpelledPitch} {f : Region} {xs : List Triad} :
    Generated .closed key f xs ↔ Functional.Generated key f xs := by
  constructor <;> rintro ⟨t, hs, h⟩
  · exact ⟨t, hs, closed_derives_iff.mp h⟩
  · exact ⟨t, hs, closed_derives_iff.mpr h⟩

namespace Examples

def cMajor : SpelledPitch := ⟨.C, 0, 4⟩
def tonic : Triad := ⟨cMajor, ⟨.E, 0, 4⟩, ⟨.G, 0, 4⟩⟩
def leadingTone : Triad := ⟨⟨.B, 0, 4⟩, ⟨.D, 0, 5⟩, ⟨.F, 0, 5⟩⟩
def wrongSpelling : Triad := ⟨⟨.B, -1, 4⟩, ⟨.D, 0, 5⟩, ⟨.F, 0, 5⟩⟩
def wrongInterval : Triad := ⟨⟨.B, 0, 4⟩, ⟨.D, -1, 5⟩, ⟨.F, 0, 5⟩⟩
def majorLeadingTone : Triad := ⟨⟨.B, 0, 4⟩, ⟨.D, 1, 5⟩, ⟨.F, 1, 5⟩⟩

theorem leading_tone_addition :
    LeadingToneRealizes cMajor leadingTone ∧
    ¬ Realizes cMajor .dominant leadingTone ∧
    Derives .leadingTone cMajor .dominant (.event leadingTone) ∧
    ¬ Derives .closed cMajor .dominant (.event leadingTone) := by
  refine ⟨by decide, by decide, .terminal (Or.inr (by decide)), ?_⟩
  intro h
  have invalid : ¬ terminalRealizes .closed cMajor .dominant leadingTone := by decide
  exact invalid h.head_terminal

theorem rejects_wrong_spelling : ¬ LeadingToneRealizes cMajor wrongSpelling := by
  decide

theorem rejects_wrong_interval : ¬ LeadingToneRealizes cMajor wrongInterval := by
  decide

theorem rejects_major_quality : ¬ LeadingToneRealizes cMajor majorLeadingTone := by
  decide

theorem extended_cadence :
    Generated .leadingTone cMajor .tonic [leadingTone, tonic] := by
  refine ⟨.join .right (.event leadingTone) (.event tonic), rfl, ?_⟩
  exact .resolve (.terminal (Or.inr (by decide))) (by decide)

end Examples

end Musiclib.Syntax.Functional.LeadingToneGrammar
