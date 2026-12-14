import Core.Repeats

namespace Musiclib.Core.Repeats

structure Cursor where
  source : Position
  rounds : List ℕ

structure JumpRules where
  score : Passage
  initial : Cursor
  exit : Cursor → Prop
  route : Cursor → Bool → Cursor → Prop

namespace JumpRules

inductive Step (r : JumpRules) : Cursor → Option (Cursor × Event) → Cursor → Prop where
  | silent {s t} : ¬ r.exit s → r.route s false t → Step r s none t
  | play {s t e} : ¬ r.exit s → r.route s true t → r.score.read s.source = some e →
      Step r s (some (s, e)) t

inductive Trace (r : JumpRules) : Cursor → List (Cursor × Event) → Prop where
  | stop {s} : r.exit s → Trace r s []
  | next {s t o xs} : Step r s o t → Trace r t xs → Trace r s (o.toList ++ xs)

variable (r : JumpRules)

theorem read_output {s xs} (h : r.Trace s xs) {v} (hv : v ∈ xs) :
    r.score.read v.1.source = some v.2 := by
  induction h with
  | stop => cases hv
  | next step _ ih =>
    rcases List.mem_append.mp hv with h | h
    · cases step with
      | silent => cases h
      | play _ _ he =>
        have eq : v = _ := List.mem_singleton.mp h
        subst v
        exact he
    · exact ih h

variable {α : Type*} {lt : α → α → Prop} (wf : WellFounded lt) (rank : Cursor → α)
  (decrease : ∀ {s o t}, r.Step s o t → lt (rank t) (rank s))

include wf decrease in
theorem no_infinite (states : ℕ → Cursor) (output : ℕ → Option (Cursor × Event)) :
    ¬ ∀ n, r.Step (states n) (output n) (states (n + 1)) := by
  intro h
  suffices ∀ a, ∀ n, rank (states n) = a → False from this _ 0 rfl
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro n e
    subst a
    exact ih _ (decrease (h n)) (n + 1) rfl

include wf decrease in
theorem reaches_exit (progress : ∀ s, r.exit s ∨ ∃ o t, r.Step s o t) :
    ∃ xs, r.Trace r.initial xs ∧ ∀ v ∈ xs, r.score.read v.1.source = some v.2 := by
  suffices ∀ a, ∀ s, rank s = a → ∃ xs, r.Trace s xs by
    obtain ⟨xs, hx⟩ := this _ r.initial rfl
    exact ⟨xs, hx, fun _ hv ↦ r.read_output hx hv⟩
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro s e
    subst a
    rcases progress s with hx | ⟨o, t, step⟩
    · exact ⟨[], .stop hx⟩
    obtain ⟨xs, hx⟩ := ih _ (decrease step) t rfl
    exact ⟨_, .next step hx⟩

end JumpRules
end Musiclib.Core.Repeats
