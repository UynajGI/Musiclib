import Syntax.Analysis.Projectivity

namespace Musiclib.Syntax.Analysis.GTTM

namespace Group

structure Occurrence where
  start : ℕ
  events : List Attack
  deriving DecidableEq

def Occurrence.stop (o : Occurrence) := o.start + o.events.length

def Occurrence.covers (o : Occurrence) (i : ℕ) := o.start ≤ i ∧ i < o.stop

def occurrences : Group → ℕ → List Occurrence
  | .block x xs, i => [⟨i, x :: xs⟩]
  | .split l r, i => ⟨i, l.events ++ r.events⟩ ::
      (l.occurrences i ++ r.occurrences (i + l.events.length))

theorem forget_positions (g : Group) (i : ℕ) :
    (g.occurrences i).map Occurrence.events = g.parts := by
  induction g generalizing i with
  | block => rfl
  | split l r hl hr => simp [occurrences, parts, hl, hr]

theorem root_occurs (g : Group) (i : ℕ) : ⟨i, g.events⟩ ∈ g.occurrences i := by
  cases g <;> simp [occurrences, events]

theorem locate {g : Group} {i : ℕ} {o : Occurrence} (h : o ∈ g.occurrences i) :
    o.events ≠ [] ∧ ∃ pre post, g.events = pre ++ o.events ++ post ∧ o.start = i + pre.length := by
  induction g generalizing i with
  | block a xs =>
    rw [occurrences, List.mem_singleton] at h
    subst o
    exact ⟨by simp, [], [], by simp [events]⟩
  | split l r hl hr =>
    rw [occurrences, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨(split l r).nonempty, [], [], by simp [events]⟩
    · obtain ⟨ne, pre, post, eq, start⟩ := hl h
      exact ⟨ne, pre, post ++ r.events, by simp [events, eq, start, List.append_assoc]⟩
    · obtain ⟨ne, pre, post, eq, start⟩ := hr h
      exact ⟨ne, l.events ++ pre, post, by simp [events, eq, start, List.append_assoc,
        Nat.add_assoc]⟩

theorem bounds {g : Group} {i : ℕ} {o : Occurrence} (h : o ∈ g.occurrences i) :
    i ≤ o.start ∧ o.start < o.stop ∧ o.stop ≤ i + g.events.length := by
  obtain ⟨ne, pre, post, eq, start⟩ := locate h
  have len := List.length_pos_of_ne_nil ne
  simp only [Occurrence.stop, eq, List.length_append, start]
  omega

theorem nested (g : Group) (i : ℕ) {x y : Occurrence}
    (hx : x ∈ g.occurrences i) (hy : y ∈ g.occurrences i) :
    x.stop ≤ y.start ∨ y.stop ≤ x.start ∨ (x.start ≤ y.start ∧ y.stop ≤ x.stop) ∨
      (y.start ≤ x.start ∧ x.stop ≤ y.stop) := by
  induction g generalizing i with
  | block =>
    simp only [occurrences, List.mem_singleton] at hx hy
    rw [hx, hy]
    exact Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
  | split l r hl hr =>
    have bx := bounds hx
    have by' := bounds hy
    rw [occurrences, List.mem_cons, List.mem_append] at hx hy
    rcases hx with rfl | hx | hx
    · exact Or.inr (Or.inr (Or.inl ⟨by'.1, by'.2.2⟩))
    · rcases hy with rfl | hy | hy
      · exact Or.inr (Or.inr (Or.inr ⟨bx.1, bx.2.2⟩))
      · exact hl i hx hy
      · exact Or.inl ((bounds hx).2.2.trans (bounds hy).1)
    · rcases hy with rfl | hy | hy
      · exact Or.inr (Or.inr (Or.inr ⟨bx.1, bx.2.2⟩))
      · exact Or.inr (Or.inl ((bounds hy).2.2.trans (bounds hx).1))
      · exact hr _ hx hy

theorem partition (l r : Group) (i j : ℕ) :
    let parent : Occurrence := ⟨i, (split l r).events⟩
    let left : Occurrence := ⟨i, l.events⟩
    let right : Occurrence := ⟨left.stop, r.events⟩
    left ∈ (split l r).occurrences i ∧ right ∈ (split l r).occurrences i ∧
    (parent.covers j ↔ left.covers j ∨ right.covers j) ∧
    ¬ (left.covers j ∧ right.covers j) := by
  intro parent left right
  rw [occurrences, List.mem_cons, List.mem_cons, List.mem_append, List.mem_append]
  refine ⟨Or.inr (Or.inl (root_occurs l i)), Or.inr (Or.inr (root_occurs r _)), ?_⟩
  simp only [parent, right, left, Occurrence.covers, Occurrence.stop, events, List.length_append]
  omega

end Group

theorem four_layers_iff {d : Musiclib.Core.Duration} {b u : Musiclib.Core.Voice}
    {g : Group} {m : Meter} {t p : Tree} :
    FourLayers d b u g m t p ↔ Matches d b u g.events ∧ TimeSpan m g t ∧ p.surface = g.events := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, ?_⟩
  rintro ⟨matched, ts, eq⟩
  refine ⟨matched, ts, eq, projective_of_ordered p ?_⟩
  rw [Ordered, eq]
  exact matched.2.1

namespace Example

theorem repeated_position :
    let g := Group.split (.block opening []) (.block opening [])
    let p : Tree := .join .left (.event opening) (.event opening)
    g.parts = [[opening, opening], [opening], [opening]] ∧
    (g.occurrences 0).map Group.Occurrence.start = [0, 0, 1] ∧
    WeakOrdered p ∧ ¬ Ordered p ∧ Prolongation g p := by
  dsimp only
  exact ⟨rfl, rfl, by decide, by decide, rfl, projective_of_weak _ (by decide)⟩

end Example
end Musiclib.Syntax.Analysis.GTTM
