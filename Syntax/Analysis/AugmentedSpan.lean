import Syntax.Analysis.RuleCriteria

namespace Musiclib.Syntax.Analysis.GTTM.Segmentation
open Musiclib.Core

def stop (beat next : ℕ) : List ℕ → ℕ
  | [] => next
  | g :: gs => if beat < g then min g (stop beat next gs) else stop beat next gs

theorem before_stop (beat next t : ℕ) (gs : List ℕ) :
    t < stop beat next gs ↔ t < next ∧ ∀ g ∈ gs, beat < g → t < g := by
  induction gs with
  | nil => simp [stop]
  | cons g gs ih =>
    by_cases h : beat < g
    · simp [stop, h, lt_min_iff, ih, and_left_comm]
    · simp [stop, h, ih]

theorem positive {beat next : ℕ} (h : beat < next) (gs : List ℕ) : beat < stop beat next gs :=
  (before_stop beat next beat gs).mpr ⟨h, fun _ _ hg ↦ hg⟩

def starts (prev beat : ℕ) (gs : List ℕ) :=
  gs.filter fun g ↦ decide (prev < g ∧ g < beat)

theorem starts_iff (prev beat g : ℕ) (gs : List ℕ) :
    g ∈ starts prev beat gs ↔ g ∈ gs ∧ prev < g ∧ g < beat := by simp [starts]

def passage (lo hi : ℕ) (xs : List Attack) :=
  xs.filter fun a ↦ decide (lo ≤ a.tick ∧ a.tick < hi)

theorem passage_iff (lo beat next : ℕ) (gs : List ℕ) (xs : List Attack) (a : Attack) :
    a ∈ passage lo (stop beat next gs) xs ↔ a ∈ xs ∧ lo ≤ a.tick ∧ a.tick < next ∧
      ∀ g ∈ gs, beat < g → a.tick < g := by
  simp [passage, before_stop]

theorem extra {beat next : ℕ} (g : ℕ) (gs : List ℕ)
    (step : beat < next) (xs : List Attack) (a : Attack) :
    a ∈ passage g (stop beat next gs) xs ∧ a ∉ passage beat (stop beat next gs) xs ↔
      a ∈ passage g beat xs := by
  have hs := positive step gs
  simp only [passage, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha,lo,hi⟩,out⟩
    exact ⟨ha, lo, lt_of_not_ge fun hb ↦ out ⟨ha,hb,hi⟩⟩
  · rintro ⟨ha,lo,hi⟩
    exact ⟨⟨ha,lo,hi.trans hs⟩, fun hb ↦ (not_le.mpr hi) hb.2.1⟩

theorem split {g beat hi : ℕ} (hg : g ≤ beat) (hh : beat ≤ hi) (xs : List Attack)
    (ordered : xs.Pairwise (fun a b ↦ a.tick ≤ b.tick)) :
    passage g hi xs = passage g beat xs ++ passage beat hi xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    unfold passage at ih ⊢
    simp only [List.filter_cons, decide_eq_true_eq, ih rest]
    by_cases h : a.tick < beat
    · by_cases lo : g ≤ a.tick <;> simp [h, h.trans_le hh, not_le.mpr h, lo]
    have ha := le_of_not_gt h
    have empty : passage g beat xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b hb
      obtain ⟨hb,_,lt⟩ := (by simpa [passage] using hb : b ∈ xs ∧ g ≤ b.tick ∧ b.tick < beat)
      exact (not_lt.mpr (ha.trans (first b hb))) lt
    unfold passage at empty
    rw [empty]
    simp [h, ha, hg.trans ha]

def spansAt (prev beat next : ℕ) (gs : List ℕ) (xs : List Attack) :=
  (beat :: starts prev beat gs).map fun lo ↦ passage lo (stop beat next gs) xs

theorem spansAt_iff (prev beat next : ℕ) (gs : List ℕ) (xs ys : List Attack) :
    ys ∈ spansAt prev beat next gs xs ↔ ∃ lo, (lo = beat ∨ lo ∈ gs ∧ prev < lo ∧ lo < beat) ∧
      passage lo (stop beat next gs) xs = ys := by
  simp only [spansAt, List.mem_map, List.mem_cons, starts_iff]

def check (t : Tree) (parts : List (List Attack)) :=
  parts.all fun ys ↦ ys.isEmpty || ((spans t).map MusicTree.surface).contains ys

theorem check_iff (t : Tree) (parts : List (List Attack)) :
    check t parts = true ↔ ∀ ys ∈ parts, ys ≠ [] → ∃ sub ∈ spans t,
      sub.surface = ys ∧ ys[headPosition sub]? = some sub.head := by
  simp only [check, List.all_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem]
  constructor
  · intro h ys hy ne
    obtain ⟨sub,hs,rfl⟩ := List.mem_map.mp ((h ys hy).resolve_left ne)
    exact ⟨sub,hs,rfl,head_at_position sub⟩
  · intro h ys hy
    by_cases he : ys = []
    · exact Or.inl he
    obtain ⟨sub,hs,eq,_⟩ := h ys hy he
    exact Or.inr (List.mem_map.mpr ⟨sub,hs,eq⟩)

open Musiclib.Syntax.Analysis.GTTM.Example

theorem upbeat : spansAt 0 4 8 [3,6] phrase.events = [[closing],[dominant,closing]] ∧
    check timeTree (spansAt 0 4 8 [3,6] phrase.events) = true ∧
    check prolongTree (spansAt 0 4 8 [] phrase.events) = true ∧
    check prolongTree (spansAt 0 4 8 [3,6] phrase.events) = false := by decide +kernel

theorem several : starts 0 4 [0,1,3,4,6] = [1,3] ∧ stop 4 8 [0,1,3,4,6] = 6 ∧
    check timeTree (spansAt 0 4 8 [0,1,3,4,6] phrase.events) = false := by decide +kernel

end Musiclib.Syntax.Analysis.GTTM.Segmentation
