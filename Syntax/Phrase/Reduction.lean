import Mathlib.Logic.Relation
import Syntax.Phrase.Ornament

namespace Musiclib.Syntax.Phrase.Ornament
open Musiclib.Core

abbrev LocalRule := SpelledPitch → SpelledPitch → SpelledPitch → Prop

def passing (a b c : SpelledPitch) : Prop :=
  (above a b ∧ above b c) ∨ (above c b ∧ above b a)

def neighbor (a b c : SpelledPitch) : Prop := a = c ∧ neighboring a b

inductive Cut (P : LocalRule) : List SpelledPitch → List SpelledPitch → Prop
  | first {a b c xs} (h : P a b c) : Cut P (a :: b :: c :: xs) (a :: c :: xs)
  | later {xs ys} (a : SpelledPitch) (h : Cut P xs ys) : Cut P (a :: xs) (a :: ys)

variable {P : LocalRule} {xs ys zs : List SpelledPitch}

theorem Cut.length (h : Cut P xs ys) : xs.length = ys.length + 1 ∧ 3 ≤ xs.length := by
  induction h with
  | first _ => simp
  | later _ _ ih => simp only [List.length_cons]; omega

theorem terminating (P : LocalRule) : WellFounded (fun ys xs ↦ Cut P xs ys) := by
  apply Subrelation.wf _ (measure (List.length (α := SpelledPitch))).wf
  intro ys xs h
  exact Nat.lt_of_succ_le h.length.1.ge

def Normal (P : LocalRule) (xs : List SpelledPitch) := ∀ ys, ¬ Cut P xs ys

theorem normal_form (P : LocalRule) (xs : List SpelledPitch) :
    ∃ ys, Relation.ReflTransGen (Cut P) xs ys ∧ Normal P ys := by
  induction xs using (terminating P).induction with
  | h xs ih =>
    by_cases h : ∃ ys, Cut P xs ys
    · obtain ⟨ys, step⟩ := h
      obtain ⟨zs, path, done⟩ := ih ys step
      exact ⟨zs, path.head step, done⟩
    · exact ⟨xs, .refl, fun ys step ↦ h ⟨ys, step⟩⟩

theorem short_unique (bound : xs.length ≤ 3) (h : Cut P xs ys) (k : Cut P xs zs) :
    ys = zs := by
  cases h with
  | later _ step => simp only [List.length_cons] at bound; have := step.length.2; omega
  | first _ =>
    cases k with
    | first _ => rfl
    | later _ step =>
      have := step.length.2
      simp only [List.length_cons] at this bound
      omega

theorem Cut.prepend (h : Cut P xs ys) (front : List SpelledPitch) :
    Cut P (front ++ xs) (front ++ ys) := by
  induction front with
  | nil => exact h
  | cons a _ ih => exact .later a ih

theorem disjoint_steps {a b c : SpelledPitch} (h : P a b c) (k : Cut P xs ys) :
    Cut P (a :: b :: c :: xs) (a :: c :: xs) ∧
    Cut P (a :: b :: c :: xs) (a :: b :: c :: ys) ∧
    Cut P (a :: c :: xs) (a :: c :: ys) ∧ Cut P (a :: b :: c :: ys) (a :: c :: ys) :=
  ⟨.first h, k.prepend [a, b, c], k.prepend [a, c], .first h⟩

theorem triple_normal (a b c : SpelledPitch) : Normal P [a, b, c] ↔ ¬ P a b c := by
  refine ⟨fun h p ↦ h _ (.first p), ?_⟩
  intro h ys step
  cases step with
  | first p => exact h p
  | later _ k => exact (by decide : ¬ 3 ≤ 2) k.length.2

theorem passing_fork :
    let c : SpelledPitch := ⟨.C, 0, 4⟩
    let d : SpelledPitch := ⟨.D, 0, 4⟩
    let e : SpelledPitch := ⟨.E, 0, 4⟩
    let f : SpelledPitch := ⟨.F, 0, 4⟩
    Cut passing [c, d, e, f] [c, e, f] ∧ Cut passing [c, d, e, f] [c, d, f] ∧
    Normal passing [c, e, f] ∧ Normal passing [c, d, f] ∧ [c, e, f] ≠ [c, d, f] ∧
    neighbor c d c ∧ ¬ passing c d c := by
  dsimp only
  rw [triple_normal, triple_normal]
  refine ⟨.first ?_, .later _ (.first ?_), ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | decide +kernel | unfold passing; decide +kernel | unfold neighbor; decide +kernel

end Musiclib.Syntax.Phrase.Ornament
