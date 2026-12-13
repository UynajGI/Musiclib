import Syntax.Analysis.Reduction

namespace Musiclib.Syntax.Analysis.GTTM

abbrev Ordered (t : Tree) := t.surface.Pairwise (fun a b ↦ a.tick < b.tick)

abbrev WeakOrdered (t : Tree) := t.surface.Pairwise (fun a b ↦ a.tick ≤ b.tick)

private def link (s : HeadSide) (l r : Tree) : Branch :=
  match s with
  | .left => ⟨l.head, r.head⟩
  | .right => ⟨r.head, l.head⟩

private theorem join_links (s : HeadSide) (l r : Tree) :
    branches (.join s l r) = link s l r :: (branches l ++ branches r) := by cases s <;> rfl

private theorem ends {t : Tree} {e : Branch} (he : e ∈ branches t) :
    e.parent ∈ t.surface ∧ e.child ∈ t.surface := by
  induction t with
  | event => cases he
  | join s l r hl hr =>
    rw [join_links, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h | h
    · cases s <;> simp [link, MusicTree.surface, MusicTree.head_mem_surface]
    · exact ⟨List.mem_append_left _ (hl h).1, List.mem_append_left _ (hl h).2⟩
    · exact ⟨List.mem_append_right _ (hr h).1, List.mem_append_right _ (hr h).2⟩

private theorem side_of_head {t : Tree} (ordered : WeakOrdered t) {e : Branch}
    (he : e ∈ branches t) :
    (t.head.tick < e.child.tick → t.head.tick ≤ e.parent.tick) ∧
    (e.child.tick < t.head.tick → e.parent.tick ≤ t.head.tick) := by
  induction t with
  | event => cases he
  | join s l r hl hr =>
    obtain ⟨ol, or', sep⟩ := List.pairwise_append.mp ordered
    rw [join_links, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h | h
    · cases s <;> simp [MusicTree.head, link]
    · cases s with
      | left => exact hl ol h
      | right =>
        have hp := sep _ (ends h).1 _ r.head_mem_surface
        have hc := sep _ (ends h).2 _ r.head_mem_surface
        exact ⟨fun a ↦ False.elim (hc.not_gt a), fun _ ↦ hp⟩
    · cases s with
      | right => exact hr or' h
      | left =>
        have hp := sep _ l.head_mem_surface _ (ends h).1
        have hc := sep _ l.head_mem_surface _ (ends h).2
        exact ⟨fun _ ↦ hp, fun a ↦ False.elim (hc.not_gt a)⟩

private theorem parent {t : Tree} {x : Attack} (hx : x ∈ t.surface) (hn : x ≠ t.head) :
    ∃ f ∈ branches t, f.child = x := by
  have h := (head_and_children t).mem_iff.mpr hx
  exact List.mem_map.mp ((List.mem_cons.mp h).resolve_left hn)

theorem projective_of_weak (t : Tree) (ho : WeakOrdered t) :
    Projective t.surface (branches t) := by
  induction t with
  | event => intro e he; cases he
  | join s l r hl hr =>
    obtain ⟨ol, or', sep⟩ := List.pairwise_append.mp ho
    rw [join_links, MusicTree.surface]
    intro e he x hx ha hb
    rw [List.mem_cons, List.mem_append] at he
    rw [List.mem_append] at hx
    have liftL (f : Branch) (hf : f ∈ branches l) :
        f ∈ link s l r :: (branches l ++ branches r) := by simp [hf]
    have liftR (f : Branch) (hf : f ∈ branches r) :
        f ∈ link s l r :: (branches l ++ branches r) := by simp [hf]
    rcases he with rfl | he | he
    · have lr := sep _ l.head_mem_surface _ r.head_mem_surface
      have lo : (link s l r).start = l.head.tick := by
        cases s <;> simp [link, Branch.start, min_eq_left lr, min_eq_right lr]
      have hi : (link s l r).stop = r.head.tick := by
        cases s <;> simp [link, Branch.stop, max_eq_left lr, max_eq_right lr]
      rw [lo] at ha ⊢
      rw [hi] at hb ⊢
      rcases hx with hx | hx
      · obtain ⟨f, hf, rfl⟩ := parent hx (fun e ↦ ha.ne (by rw [e]))
        exact ⟨f, liftL f hf, rfl, (side_of_head ol hf).1 ha,
          sep _ (ends hf).1 _ r.head_mem_surface⟩
      · obtain ⟨f, hf, rfl⟩ := parent hx (fun e ↦ hb.ne (by rw [e]))
        exact ⟨f, liftR f hf, rfl, sep _ l.head_mem_surface _ (ends hf).1,
          (side_of_head or' hf).2 hb⟩
    · rcases hx with h | h
      · obtain ⟨f, hf, rest⟩ := hl ol e he x h ha hb
        exact ⟨f, liftL f hf, rest⟩
      · exact False.elim ((max_le (sep _ (ends he).1 _ h) (sep _ (ends he).2 _ h)).not_gt hb)
    · rcases hx with h | h
      · exact False.elim ((le_min (sep _ h _ (ends he).1) (sep _ h _ (ends he).2)).not_gt ha)
      · obtain ⟨f, hf, rest⟩ := hr or' e he x h ha hb
        exact ⟨f, liftR f hf, rest⟩

theorem projective_of_ordered (t : Tree) (ho : Ordered t) : Projective t.surface (branches t) :=
  projective_of_weak t (ho.imp fun h ↦ h.le)

end Musiclib.Syntax.Analysis.GTTM
