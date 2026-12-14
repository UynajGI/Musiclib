import Syntax.Phrase.Correspondence

namespace Musiclib.Syntax.Phrase.Edit
open Musiclib.Core Musiclib.Syntax.Fugue

def consumes : List Step → ℕ × ℕ
  | [] => (0, 0)
  | .insert :: p => ((consumes p).1, (consumes p).2 + 1)
  | .erase :: p => ((consumes p).1 + 1, (consumes p).2)
  | .replace :: p | .keep :: p => ((consumes p).1 + 1, (consumes p).2 + 1)

theorem Aligned.consumes_eq {xs ys : Subject} {p} (h : Aligned xs ys p) :
    consumes p = (xs.length, ys.length) := by
  induction h with
  | done => rfl
  | both x y _ ih => by_cases e : x = y <;> simp [pair, e, consumes, ih]
  | erase _ _ ih | insert _ _ ih => simp [consumes, ih]

def Changes (xs ys : Subject) (p : List Step) :=
  ∀ j i, link p j = some (i, .replace) → xs[i]? ≠ ys[j]?

theorem noKeep_iff (xs ys : Subject) (p : List Step) (hk : .keep ∉ p) :
    Aligned xs ys p ↔ consumes p = (xs.length, ys.length) ∧ Changes xs ys p := by
  constructor
  · intro h
    refine ⟨h.consumes_eq, ?_⟩
    intro j i he
    obtain ⟨x, y, hx, hy, hxy⟩ := h.correspondence j i .replace he
    rw [hx, hy]
    exact fun e ↦ (pair_iff x y).2.mp hxy (Option.some.inj e)
  induction p generalizing xs ys with
  | nil =>
    rintro ⟨h, _⟩
    cases xs <;> cases ys <;> simp [consumes] at h
    exact .done
  | cons s p ih =>
    have hn : Step.keep ∉ p := fun h ↦ hk (List.mem_cons_of_mem _ h)
    rintro ⟨h, hc⟩
    cases s with
    | keep => exact (hk (by simp)).elim
    | erase =>
      cases xs with
      | nil => simp [consumes] at h
      | cons x xs =>
        refine .erase x (ih xs ys hn ⟨?_, ?_⟩)
        · simp [consumes] at h
          exact Prod.ext h.1 h.2
        intro j i he
        exact hc j (i + 1) (by simp [link, he, advance])
    | insert =>
      cases ys with
      | nil => simp [consumes] at h
      | cons y ys =>
        refine .insert y (ih xs ys hn ⟨?_, ?_⟩)
        · simp [consumes] at h
          exact Prod.ext h.1 h.2
        intro j i he
        exact hc (j + 1) i he
    | replace =>
      cases xs with
      | nil => simp [consumes] at h
      | cons x xs =>
        cases ys with
        | nil => simp [consumes] at h
        | cons y ys =>
          have ne : x ≠ y := fun e ↦ hc 0 0 rfl (congrArg some e)
          rw [← (pair_iff x y).2.mpr ne]
          refine .both x y (ih xs ys hn ⟨?_, ?_⟩)
          · simp [consumes] at h
            exact Prod.ext h.1 h.2
          intro j i he
          exact hc (j + 1) (i + 1) (by simp [link, he, advance])

theorem replacement_iff (g : Motive.Transform) (xs ys : Subject) (k a n : ℕ) (p : List Step)
    (hk : .keep ∉ p) :
    (a, n, p) ∈ allMatches g xs ys k ↔ a + n ≤ ys.length ∧ consumes p = (xs.length, n) ∧
      cost p ≤ k ∧ Changes (Motive.act g xs) ((ys.drop a).take n) p := by
  rw [allMatches_iff, noKeep_iff _ _ _ hk, Motive.size]
  by_cases h : a + n ≤ ys.length
  · have e : ((ys.drop a).take n).length = n := by
      rw [List.length_take, List.length_drop, min_eq_left (by omega)]
    rw [e]
    exact and_congr Iff.rfl ⟨fun ⟨⟨x, y⟩, z⟩ ↦ ⟨x, z, y⟩, fun ⟨x, z, y⟩ ↦ ⟨⟨x, y⟩, z⟩⟩
  · simp [h]

theorem deletion_iff (g : Motive.Transform) (xs ys : Subject) (k a n m : ℕ) :
    (a, n, List.replicate m .erase) ∈ allMatches g xs ys k ↔
      a ≤ ys.length ∧ n = 0 ∧ m = xs.length ∧ m ≤ k := by
  have hc : consumes (List.replicate m .erase) = (m, 0) := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, consumes, ih]
  constructor
  · intro h
    have hn : Step.keep ∉ List.replicate m .erase := by simp
    obtain ⟨ha, he, hb, _⟩ := (replacement_iff g xs ys k a n _ hn).mp h
    rw [hc] at he
    obtain ⟨hm, hz⟩ := Prod.mk.inj he
    exact ⟨by omega, hz.symm, hm, by simpa [cost_replicate, charge] using hb⟩
  · rintro ⟨ha, rfl, rfl, hb⟩
    apply (allMatches_iff _ _ _ _ _ _ _).mpr
    exact ⟨by omega, by simpa [Motive.size] using removeAll (Motive.act g xs),
      by simpa [cost_replicate, charge] using hb⟩

def edits (s : Step) (p : List Step) := (p.filter fun t ↦ decide (t = s)).length

theorem edit_counts (p : List Step) (h : .keep ∉ p) :
    consumes p = (edits .erase p + edits .replace p, edits .insert p + edits .replace p) ∧
      cost p = edits .erase p + edits .insert p + edits .replace p := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons s p ih =>
    obtain ⟨hs, hp⟩ := (show Step.keep ≠ s ∧ Step.keep ∉ p by simpa using h)
    obtain ⟨hc, he⟩ := ih hp
    cases s <;> simp [consumes, hc, cost, he, charge, edits] at hs ⊢ <;> omega

theorem counted_iff (g : Motive.Transform) (xs ys : Subject) (k a n : ℕ) (p : List Step)
    (hk : .keep ∉ p) :
    (a, n, p) ∈ allMatches g xs ys k ↔ a + n ≤ ys.length ∧
      edits .erase p + edits .replace p = xs.length ∧
      edits .insert p + edits .replace p = n ∧
      edits .erase p + edits .insert p + edits .replace p ≤ k ∧
      Changes (Motive.act g xs) ((ys.drop a).take n) p := by
  obtain ⟨hc, he⟩ := edit_counts p hk
  rw [replacement_iff g xs ys k a n p hk, hc, he, Prod.mk.injEq, and_assoc]

end Musiclib.Syntax.Phrase.Edit
