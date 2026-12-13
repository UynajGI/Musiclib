import Syntax.Analysis.GroupIntervals

namespace Musiclib.Syntax.Analysis.GTTM

namespace Group

abbrev NoSingleton (g : Group) := ∀ xs ∈ g.parts, 2 ≤ xs.length

theorem noSingleton_split (l r : Group) :
    (split l r).NoSingleton ↔ l.NoSingleton ∧ r.NoSingleton := by
  constructor
  · intro h
    exact ⟨fun xs hx ↦ h xs (by simp [parts, hx]), fun xs hx ↦ h xs (by simp [parts, hx])⟩
  rintro ⟨hl, hr⟩ xs hx
  rw [parts, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | h | h
  · rw [List.length_append]
    exact (hl _ l.whole).trans (Nat.le_add_right _ _)
  · exact hl _ h
  · exact hr _ h

def agree {α : Type} [DecidableEq α] (f : List Attack → α) : Group → Bool
  | .block _ _ => true
  | .split l r => (decide (f l.events = f r.events) && agree f l) && agree f r

theorem agree_map {α β : Type} [DecidableEq α] [DecidableEq β] (g : Group)
    (f : List Attack → α) (π : α → β) (h : g.agree f = true) :
    g.agree (π ∘ f) = true := by
  induction g with
  | block => rfl
  | split l r hl hr =>
    simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨congrArg π h.1.1, hl h.1.2⟩, hr h.2⟩

theorem parallel_symmetric {g : Group} (h : g.agree (List.map Attack.length) = true) :
    g.agree List.length = true := by
  have eq : (List.length ∘ List.map Attack.length) = @List.length Attack := by
    funext xs
    simp
  rw [← eq]
  exact agree_map g (List.map Attack.length) List.length h

def cueCount (a b c d : Attack) : ℕ :=
  (if LocalMaximum silence a b c d then 1 else 0) +
  (if LocalMaximum onsetDistance a b c d then 1 else 0) +
  (if LocalMaximum registerDistance a b c d then 1 else 0) +
  (if a.length = b.length ∧ b.length ≠ c.length ∧ c.length = d.length then 1 else 0)

theorem cueCount_pos (a b c d : Attack) : 0 < cueCount a b c d ↔ BoundaryCue a b c d := by
  have count (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s] :
      0 < (if p then 1 else 0) + (if q then 1 else 0) +
        (if r then 1 else 0) + (if s then 1 else 0) ↔ p ∨ q ∨ r ∨ s := by
    split_ifs <;> simp_all
  exact count (LocalMaximum silence a b c d) (LocalMaximum onsetDistance a b c d)
    (LocalMaximum registerDistance a b c d)
    (a.length = b.length ∧ b.length ≠ c.length ∧ c.length = d.length)

def prominence : Group → ℕ
  | .block _ _ => 0
  | .split l r => match l.events.reverse, r.events with
    | b :: a :: _, c :: d :: _ => cueCount a b c d
    | _, _ => 0

def salient : Group → Bool
  | .block _ _ => true
  | .split l r => (decide (max l.prominence r.prominence ≤ (split l r).prominence) &&
      salient l) && salient r

def scores : Group → List ℕ
  | .block _ _ => []
  | .split l r => (split l r).prominence :: (l.scores ++ r.scores)

theorem salient_descendant (g : Group) (h : g.salient = true) {n : ℕ} (hn : n ∈ g.scores) :
    n ≤ g.prominence := by
  induction g with
  | block => cases hn
  | split l r hl hr =>
    simp only [salient, Bool.and_eq_true, decide_eq_true_eq, max_le_iff] at h
    rw [scores, List.mem_cons, List.mem_append] at hn
    rcases hn with rfl | hn | hn
    · exact le_rfl
    · exact (hl h.1.2 hn).trans h.1.1.1
    · exact (hr h.2 hn).trans h.1.1.2

end Group

abbrev PrefersDuration (m : Meter) (xs : List Attack) :=
  ∀ a ∈ xs, ∀ b ∈ xs, a.length < b.length → m.strength a.tick < m.strength b.tick

theorem longest_head {m : Meter} {t : Tree} (hd : PrefersDuration m t.surface)
    (hm : PrefersMeter m t) {a : Attack} (ha : a ∈ t.surface) : a.length ≤ t.head.length := by
  by_contra! h
  exact (hm _ (whole_span t) _ ha).not_gt (hd _ t.head_mem_surface _ ha h)

theorem importance_le {t p : Tree} (h : PrefersSpan t p) {a b : Attack}
    (hab : Depends (branches p) a b) : importance t b ≤ importance t a := by
  induction hab with
  | root => exact le_rfl
  | step he _ ih => exact ih.trans (h _ he)

theorem important_head {t p : Tree} (h : PrefersSpan t p) {a : Attack} (ha : a ∈ p.surface) :
    importance t a ≤ importance t p.head := importance_le h (connected p ha)

theorem group_preferences {m : Meter} {g : Group} {t p : Tree} (ts : TimeSpan m g t)
    (pr : Prolongation g p) (hm : PrefersMeter m t) (hp : PrefersSpan t p)
    {xs : List Attack} (hx : xs ∈ g.parts) :
    ∃ sub ∈ spans t, sub.surface = xs ∧ importance t sub.head ≤ importance t p.head ∧
      ∀ a ∈ xs, m.strength a.tick ≤ m.strength sub.head.tick := by
  obtain ⟨sub, hs, eq, mem⟩ := group_head ts hx
  obtain ⟨pre, post, loc⟩ := g.contiguous hx
  have h : sub.head ∈ p.surface := by
    rw [pr.1, loc]
    exact List.mem_append_left _ (List.mem_append_right _ mem)
  exact ⟨sub, hs, eq, important_head hp h, eq ▸ hm sub hs⟩

def maxima (xs : List Branch) (f : Branch → ℕ) : List Branch :=
  xs.filter fun e ↦ decide (∀ b ∈ xs, f b ≤ f e)

theorem mem_maxima {xs : List Branch} {f : Branch → ℕ} {e : Branch} :
    e ∈ maxima xs f ↔ e ∈ xs ∧ ∀ b ∈ xs, f b ≤ f e := by simp [maxima]

theorem common_maxima (xs : List Branch) (f g : Branch → ℕ) (e : Branch) :
    e ∈ maxima xs f ∧ e ∈ maxima xs g ↔
    e ∈ xs ∧ ∀ b ∈ xs, ∀ c ∈ xs, f b + g c ≤ f e + g e := by
  rw [mem_maxima, mem_maxima]
  constructor
  · rintro ⟨⟨he, hf⟩, _, hg⟩
    exact ⟨he, fun b hb c hc ↦ Nat.add_le_add (hf _ hb) (hg _ hc)⟩
  rintro ⟨he, h⟩
  exact ⟨⟨he, fun b hb ↦ Nat.le_of_add_le_add_right (h b hb e he)⟩,
    he, fun c hc ↦ Nat.le_of_add_le_add_left (h e he c hc)⟩

theorem maxima_sum {xs : List Branch} {f g : Branch → ℕ} {e : Branch}
    (hf : e ∈ maxima xs f) (hg : e ∈ maxima xs g) (b : Branch) :
    b ∈ maxima xs (fun x ↦ f x + g x) ↔ b ∈ maxima xs f ∧ b ∈ maxima xs g := by
  rw [mem_maxima, common_maxima]
  obtain ⟨he, h⟩ := (common_maxima _ _ _ _).mp ⟨hf, hg⟩
  exact ⟨fun ⟨hb, hs⟩ ↦ ⟨hb, fun x hx y hy ↦ (h x hx y hy).trans (hs _ he)⟩,
    fun ⟨hb, hs⟩ ↦ ⟨hb, fun x hx ↦ hs _ hx _ hx⟩⟩

namespace Example

theorem grouping_preferences :
    phrase.NoSingleton ∧ phrase.agree List.length = true ∧ phrase.salient = true ∧
    ¬ phrase.agree (List.map Attack.length) = true ∧
    let g := Group.split (.block opening []) (.block inversion [])
    g.agree (List.map Attack.length) = true ∧ ¬ g.NoSingleton := by decide +kernel

theorem duration_conflict :
    let g := Group.block dominant [closing]
    let early : Tree := .join .left (.event dominant) (.event closing)
    let three := Meter.triple .pulse
    TimeSpan commonTime g cadence ∧ PrefersMeter commonTime cadence ∧
    PrefersDuration commonTime g.events ∧ TimeSpan three g early ∧
    PrefersMeter three early ∧ ¬ PrefersDuration three g.events ∧
    TimeSpan three g cadence ∧ ¬ PrefersMeter three cadence := by decide +kernel

def firstRoot : Tree := .join .left firstSpan cadence

def attachments : List Branch := [⟨opening, dominant⟩, ⟨closing, dominant⟩]

theorem attachment_conflict :
    TimeSpan commonTime phrase firstRoot ∧ Prolongation phrase firstRoot ∧
    Prolongation phrase prolongTree ∧ firstRoot.head ≠ prolongTree.head ∧
    ⟨opening, dominant⟩ ∈ branches prolongTree ∧ ⟨closing, dominant⟩ ∈ branches firstRoot ∧
    maxima attachments (fun e ↦ importance firstRoot e.parent) = [⟨opening, dominant⟩] ∧
    maxima attachments Branch.stability = [⟨closing, dominant⟩] ∧
    maxima attachments (fun e ↦ importance timeTree e.parent) = [⟨closing, dominant⟩] := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM
