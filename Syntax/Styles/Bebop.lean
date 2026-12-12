import Syntax.Jazz

namespace Musiclib.Syntax.Styles.Bebop
open Musiclib.Syntax.Jazz

abbrev Tone (c : Chord) (pitch : ℕ) :=
  (pitch : PC) - c.root ∈ [0, third c.quality, 7, seventh c.quality]

abbrev Within (limit a b : ℕ) := a ≤ b + limit ∧ b ≤ a + limit

structure Accent where
  chord : Chord
  pitch : ℕ
  deriving DecidableEq

structure Beat where
  strong : Accent
  weak : ℕ
  deriving DecidableEq

structure Rules where
  scale : Quality → List PC
  maxLeap : ℕ
  chromatic : Bool

def standard : Rules :=
  ⟨fun q ↦ match q with
    | .dominant7 => [0, 2, 4, 5, 7, 9, 10]
    | .major7 => [0, 2, 4, 5, 7, 9, 11]
    | .minor7 => [0, 2, 3, 5, 7, 9, 10], 5, true⟩

abbrev Link (r : Rules) (b : Beat) (next : Accent) :=
  Tone b.strong.chord b.strong.pitch ∧ Within r.maxLeap b.strong.pitch b.weak ∧
  Within 2 b.weak next.pitch ∧ b.weak ≠ next.pitch ∧
  ((b.weak : PC) - b.strong.chord.root ∈ r.scale b.strong.chord.quality ∨
    (r.chromatic = true ∧ Within 1 b.weak next.pitch))

def chain (r : Rules) (goal : Accent) : List Beat → Bool
  | [] => decide (Tone goal.chord goal.pitch)
  | b :: bs => decide (Link r b ((bs.head?.map Beat.strong).getD goal)) && chain r goal bs

abbrev Solo (r : Rules) (chart : List Chord) (goal : Accent) (xs : List Beat) :=
  xs ≠ [] ∧ xs.map (fun b ↦ b.strong.chord) ++ [goal.chord] = chart ∧ chain r goal xs = true

abbrev Alternate (r : Rules) (chart : List Chord) (goal : Accent) (xs ys : List Beat) :=
  Solo r chart goal xs ∧ Solo r chart goal ys ∧ xs ≠ ys

theorem chain_tones {r : Rules} {goal : Accent} {xs : List Beat} (h : chain r goal xs = true) :
    Tone goal.chord goal.pitch ∧ ∀ b ∈ xs, Tone b.strong.chord b.strong.pitch := by
  induction xs with
  | nil => exact ⟨of_decide_eq_true h, fun _ hb ↦ False.elim (List.not_mem_nil hb)⟩
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := ih h.2
    refine ⟨tail.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.1
    · exact tail.2 x hx

theorem same_span {r : Rules} {chart : List Chord} {goal : Accent} {xs ys : List Beat}
    (h : Alternate r chart goal xs ys) : xs.length = ys.length := by
  have eq := congrArg List.length (h.1.2.1.trans h.2.1.2.1.symm)
  simpa using eq

private def g7 : Chord := ⟨7, .dominant7⟩
private def cMaj : Chord := ⟨0, .major7⟩
private def chartGC := [g7, g7, g7, g7, cMaj]
private def descent : List Beat :=
  [⟨⟨g7, 79⟩, 78⟩, ⟨⟨g7, 77⟩, 76⟩, ⟨⟨g7, 74⟩, 72⟩, ⟨⟨g7, 71⟩, 73⟩]
private def variation : List Beat :=
  [⟨⟨g7, 79⟩, 78⟩, ⟨⟨g7, 77⟩, 76⟩, ⟨⟨g7, 74⟩, 72⟩, ⟨⟨g7, 71⟩, 71⟩]

theorem resolving_lines : Alternate standard chartGC ⟨cMaj, 72⟩ descent variation ∧
    ¬ Solo { standard with chromatic := false } chartGC ⟨cMaj, 72⟩ descent ∧
    ¬ Solo standard chartGC ⟨cMaj, 73⟩ descent := by decide +kernel

structure WalkingBar where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def Walking (r : Rules) (rootOnOne : Bool) (c : Chord) (bar : WalkingBar) (next : Accent) :=
  (Tone c bar.one ∧ (rootOnOne = false ∨ (bar.one : PC) = c.root)) ∧
  ((bar.two : PC) - c.root ∈ r.scale c.quality ∧ Tone c bar.three) ∧
  (Within r.maxLeap bar.one bar.two ∧ Within r.maxLeap bar.two bar.three) ∧
  Link r ⟨⟨c, bar.three⟩, bar.four⟩ next ∧ Tone next.chord next.pitch

instance (r : Rules) (rootOnOne : Bool) (c : Chord) (bar : WalkingBar) (next : Accent) :
    Decidable (Walking r rootOnOne c bar next) := by
  unfold Walking
  infer_instance

theorem walk_bound {r : Rules} {root : Bool} {c : Chord} {bar : WalkingBar} {next : Accent}
    (h : Walking r root c bar next) : Within (3 * r.maxLeap + 2) bar.one next.pitch := by
  unfold Walking at h
  obtain ⟨_, _, ⟨h₁, h₂⟩, ⟨_, h₃, h₄, _, _⟩, _⟩ := h
  change Within r.maxLeap bar.three bar.four at h₃
  change Within 2 bar.four next.pitch at h₄
  unfold Within at *
  constructor <;> omega

theorem walk_to_c : Walking standard true g7 ⟨43, 45, 47, 49⟩ ⟨cMaj, 48⟩ ∧
    ¬ Walking standard true g7 ⟨43, 45, 47, 51⟩ ⟨cMaj, 48⟩ ∧
    Walking standard false g7 ⟨47, 45, 43, 47⟩ ⟨cMaj, 48⟩ ∧
    ¬ Walking standard true g7 ⟨47, 45, 43, 47⟩ ⟨cMaj, 48⟩ := by decide +kernel

abbrev Substitute (root : PC) (melody : List PC) :=
  ∀ p ∈ melody, p ∈ dominant root ∧ p ∈ dominant (root + 6)

theorem substitute_iff (root : PC) (melody : List PC) :
    Substitute root melody ↔ ∀ p ∈ melody, p ∈ guide root := by
  rw [← (tritone_substitution root).2.2.2]
  simp only [Substitute, Finset.mem_inter]

theorem tritone_melody : Substitute 7 [11, 5, 11] ∧ ¬ Substitute 7 [11, 2, 5] := by
  decide +kernel

end Musiclib.Syntax.Styles.Bebop
