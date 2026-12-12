import Core.Time

namespace Musiclib.Syntax.Styles

variable {α : Type*}

abbrev Repeats (copies : ℕ) (pattern trace : List α) :=
  2 ≤ copies ∧ pattern ≠ [] ∧ trace = (List.replicate copies pattern).flatten

theorem repeated_length {copies : ℕ} {pattern trace : List α}
    (h : Repeats copies pattern trace) : trace.length = copies * pattern.length := by
  rw [h.2.2]
  clear h
  induction copies with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem repeated_head {copies : ℕ} {pattern trace : List α}
    (h : Repeats copies pattern trace) : trace.head? = pattern.head? := by
  obtain ⟨hc, hp, rfl⟩ := h
  cases copies with
  | zero => omega
  | succ n =>
    cases pattern with
    | nil => exact False.elim (hp rfl)
    | cons x xs => rw [List.replicate_succ, List.flatten_cons, List.cons_append]; rfl

end Musiclib.Syntax.Styles
