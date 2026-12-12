import Syntax.Analysis.Grouping
import Syntax.Functional

namespace Musiclib.Syntax.Analysis.GTTM
open Musiclib.Core

abbrev Tree := MusicTree Attack

def widths : Meter → List ℕ
  | .pulse => [1]
  | .duple m => m.duple.stride :: widths m
  | .triple m => m.triple.stride :: widths m

def cells (m : Meter) (xs : List Attack) : List (List Attack) :=
  (widths m).flatMap fun w ↦ xs.map fun x ↦ xs.filter fun y ↦ x.tick / w == y.tick / w

def segments (m : Meter) : Group → List (List Attack)
  | .block a xs => (a :: xs) :: cells m (a :: xs)
  | .split l r => (l.events ++ r.events) :: (segments m l ++ segments m r)

theorem group_is_segment (m : Meter) (g : Group) {xs : List Attack} (hx : xs ∈ g.parts) :
    xs ∈ segments m g := by
  induction g with
  | block a rest =>
    have h : xs = a :: rest := by simpa [Group.parts] using hx
    simp [h, segments]
  | split l r hl hr =>
    rw [Group.parts, List.mem_cons, List.mem_append] at hx
    rw [segments, List.mem_cons, List.mem_append]
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hl h))
    · exact Or.inr (Or.inr (hr h))

def spans : Tree → List Tree
  | .event a => [.event a]
  | .join s l r => .join s l r :: (spans l ++ spans r)

theorem whole_span (t : Tree) : t ∈ spans t := by cases t <;> simp [spans]

abbrev TimeSpan (m : Meter) (g : Group) (t : Tree) : Prop :=
  t.surface = g.events ∧ ∀ xs ∈ segments m g, xs ∈ (spans t).map MusicTree.surface

theorem group_head {m : Meter} {g : Group} {t : Tree} (h : TimeSpan m g t)
    {xs : List Attack} (hx : xs ∈ g.parts) :
    ∃ sub ∈ spans t, sub.surface = xs ∧ sub.head ∈ xs := by
  obtain ⟨sub, hs, rfl⟩ := List.mem_map.mp (h.2 xs (group_is_segment m g hx))
  exact ⟨sub, hs, rfl, sub.head_mem_surface⟩

abbrev PrefersMeter (m : Meter) (t : Tree) : Prop :=
  ∀ sub ∈ spans t, ∀ a ∈ sub.surface, m.strength a.tick ≤ m.strength sub.head.tick

theorem head_on_strong_beat {m : Meter} {t : Tree} (h : PrefersMeter m t)
    {a : Attack} (ha : a ∈ t.surface) (hs : m.stride ∣ a.tick) : m.stride ∣ t.head.tick := by
  have bound := h t (whole_span t) a ha
  rw [← m.strong_iff] at hs ⊢
  rw [hs] at bound
  exact le_antisymm (m.max_strength _) bound

inductive Connection where
  | strong | weak | progression
  deriving DecidableEq

def connection (a b : Attack) : Connection :=
  if a.root = b.root then
    if a.bass = b.bass ∧ a.melody = b.melody then .strong else .weak
  else .progression

theorem progression_iff (a b : Attack) : connection a b = .progression ↔ a.root ≠ b.root := by
  unfold connection
  split
  · rename_i h
    split <;> simp [h]
  · rename_i h
    simp [h]

theorem strong_iff (a b : Attack) : connection a b = .strong ↔
    a.root = b.root ∧ a.bass = b.bass ∧ a.melody = b.melody := by
  by_cases hr : a.root = b.root <;> by_cases hb : a.bass = b.bass <;>
    by_cases hm : a.melody = b.melody <;> simp [connection, hr, hb, hm]

theorem weak_iff (a b : Attack) : connection a b = .weak ↔
    a.root = b.root ∧ (a.bass ≠ b.bass ∨ a.melody ≠ b.melody) := by
  by_cases hr : a.root = b.root <;> by_cases hb : a.bass = b.bass <;>
    by_cases hm : a.melody = b.melody <;> simp [connection, hr, hb, hm]

structure Branch where
  parent : Attack
  child : Attack
  deriving DecidableEq

def branches : Tree → List Branch
  | .event _ => []
  | .join .left l r => ⟨l.head, r.head⟩ :: (branches l ++ branches r)
  | .join .right l r => ⟨r.head, l.head⟩ :: (branches l ++ branches r)

theorem head_and_children (t : Tree) :
    (t.head :: (branches t).map Branch.child).Perm t.surface := by
  induction t with
  | event => exact List.Perm.refl _
  | join side l r hl hr =>
    cases side <;> simp only [branches, MusicTree.surface, MusicTree.head, List.map_cons,
      List.map_append]
    · apply List.Perm.trans _ (hl.append hr)
      exact List.Perm.cons _ List.perm_middle.symm
    · apply List.Perm.trans _ (hl.append hr)
      exact (List.perm_middle (a := r.head) (l₁ := l.head :: (branches l).map Branch.child)
        (l₂ := (branches r).map Branch.child)).symm

inductive Depends (links : List Branch) : Attack → Attack → Prop where
  | root (a : Attack) : Depends links a a
  | step {a b c : Attack} : ⟨a, b⟩ ∈ links → Depends links b c → Depends links a c

theorem connected (t : Tree) {a : Attack} (ha : a ∈ t.surface) :
    Depends (branches t) t.head a := by
  suffices aux : ∀ links : List Branch, (∀ e ∈ branches t, e ∈ links) →
      Depends links t.head a from aux _ (fun _ h ↦ h)
  induction t with
  | event x =>
    have hx : a = x := by simpa [MusicTree.surface] using ha
    subst a
    exact fun _ _ ↦ .root x
  | join side l r hl hr =>
    intro links incl
    have left : ∀ e ∈ branches l, e ∈ links := by
      intro e he
      apply incl
      cases side <;> simp [branches, he]
    have right : ∀ e ∈ branches r, e ∈ links := by
      intro e he
      apply incl
      cases side <;> simp [branches, he]
    rw [MusicTree.surface, List.mem_append] at ha
    cases side with
    | left =>
      rcases ha with h | h
      · exact hl h links left
      · exact .step (incl ⟨l.head, r.head⟩ (by simp [branches])) (hr h links right)
    | right =>
      rcases ha with h | h
      · exact .step (incl ⟨r.head, l.head⟩ (by simp [branches])) (hl h links left)
      · exact hr h links right

def Branch.start (e : Branch) := min e.parent.tick e.child.tick
def Branch.stop (e : Branch) := max e.parent.tick e.child.tick

abbrev Projective (xs : List Attack) (links : List Branch) : Prop :=
  ∀ e ∈ links, ∀ x ∈ xs, e.start < x.tick → x.tick < e.stop →
    ∃ f ∈ links, f.child = x ∧ e.start ≤ f.parent.tick ∧ f.parent.tick ≤ e.stop

abbrev Prolongation (g : Group) (p : Tree) : Prop :=
  p.surface = g.events ∧ Projective p.surface (branches p)

def Branch.stability (e : Branch) : ℕ :=
  match connection e.parent e.child with
  | .strong => if e.parent.tick < e.child.tick then 2 else 0
  | .weak => 1
  | .progression => if e.parent.tick < e.child.tick then 0 else 2

def importance (t : Tree) (a : Attack) :=
  ((spans t).filter fun sub ↦ decide (sub.head = a)).length

abbrev PrefersSpan (t p : Tree) : Prop :=
  ∀ e ∈ branches p, importance t e.child ≤ importance t e.parent

abbrev FourLayers (d : Duration) (b u : Voice) (g : Group) (m : Meter) (t p : Tree) : Prop :=
  Matches d b u g.events ∧ TimeSpan m g t ∧ Prolongation g p

theorem structural_pair {d : Duration} {b u : Voice} {g : Group} {m : Meter} {t p : Tree}
    (h : FourLayers d b u g m t p) : project d Attack.bass p.head ∈ soundingEvents b ∧
      project d Attack.melody p.head ∈ soundingEvents u := by
  apply matched_pair h.1
  rw [← h.2.2.1]
  exact p.head_mem_surface

namespace Example

def firstSpan : Tree := .join .left (.event opening) (.event inversion)
def cadence : Tree := .join .right (.event dominant) (.event closing)
def timeTree : Tree := .join .right firstSpan cadence
def prolongTree : Tree := .join .right (.join .left firstSpan (.event dominant)) (.event closing)

theorem full_analysis : FourLayers 1 bass upper phrase commonTime timeTree prolongTree := by
  exact ⟨score_match, by decide +kernel, by decide +kernel⟩

theorem grouping_conflict : ¬ TimeSpan commonTime phrase prolongTree := by decide +kernel

theorem metrical_choice : PrefersMeter commonTime timeTree ∧
    ¬ PrefersMeter commonTime (.join .right firstSpan (.join .left (.event dominant)
      (.event closing))) := by decide +kernel

theorem prolongation_choices : connection opening inversion = .weak ∧
    connection opening {closing with melody := opening.melody} = .strong ∧
    connection dominant closing = .progression ∧
    Branch.stability ⟨closing, dominant⟩ > Branch.stability ⟨dominant, closing⟩ := by decide

theorem span_preference : PrefersSpan timeTree prolongTree ∧
    ¬ PrefersSpan timeTree (.join .left firstSpan cadence) := by decide +kernel

theorem crossing : ¬ Projective phrase.events
    [⟨opening, dominant⟩, ⟨closing, inversion⟩, ⟨closing, opening⟩] := by decide +kernel

end Example
end Musiclib.Syntax.Analysis.GTTM
