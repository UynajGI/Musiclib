import Syntax.Analysis.Hierarchy
import Syntax.Analysis.Reduction

namespace Musiclib.Syntax.Analysis.Comparison
open Musiclib.Core Musiclib.Syntax.Schenker GTTM Hierarchy

theorem commute_iff {A : Type} (s g : A → A) (hs : Function.Idempotent s) :
    Function.Commute s g ↔ (∀ x y, s x = s y → s (g x) = s (g y)) ∧
      ∀ x, s x = x → s (g x) = g x := by
  constructor
  · intro h
    exact ⟨fun x y eq ↦ (h x).trans ((congrArg g eq).trans (h y).symm),
      fun x eq ↦ (h x).trans (congrArg g eq)⟩
  rintro ⟨fiber, fixed⟩ x
  exact (fiber x (s x) (hs x).symm).trans (fixed (s x) (hs x))

def mark (ref : Attack → NoteRef) : Tree → IndexedMelody
  | .event a => .event (ref a)
  | .join s l r => .join s (mark ref l) (mark ref r)

theorem marked_head (ref : Attack → NoteRef) (t : Tree) : (mark ref t).head = ref t.head := by
  induction t with
  | event => rfl
  | join s l r hl hr => cases s <;> simp [mark, MusicTree.head, hl, hr]

theorem marked_surface (ref : Attack → NoteRef) (t : Tree) :
    (mark ref t).surface = t.surface.map ref := by
  induction t <;> simp_all [MusicTree.surface, mark]

def projects {u : Voice} (r : Reading u) (t : Tree) (ref : Attack → NoteRef) :=
  Function.Commute (fun _ : NoteRef ↦ r.background.head) (fun _ : NoteRef ↦ ref t.head)

theorem projects_iff {u : Voice} (r : Reading u) (t : Tree) (ref : Attack → NoteRef) :
    projects r t ref ↔ r.background.head = ref t.head :=
  ⟨fun h ↦ h r.background.head, fun h _ ↦ h⟩

theorem same_tree {u : Voice} (r : Reading u) (t : Tree) (ref : Attack → NoteRef)
    (h : r.foreground = mark ref t) : projects r t ref := by
  rw [projects_iff, ← retained_head r.stages.collapse, h, marked_head]

abbrev SameInput (d : Duration) (b u : Voice) (t : Tree) (ref : Attack → NoteRef) :=
  Matches d b u t.surface ∧ t.surface.map ref = references u

theorem retained_attack {d : Duration} {b u : Voice} {t : Tree} {ref : Attack → NoteRef}
    (h : SameInput d b u t ref) (r : Reading u) :
    ∃ a ∈ t.surface, ref a = r.background.head ∧
      project d Attack.bass a ∈ soundingEvents b ∧
      project d Attack.melody a ∈ soundingEvents u := by
  have mem := (retained_events r.stages.collapse).subset r.background.head_mem_surface
  rw [r.source, ← h.2] at mem
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
  exact ⟨a, ha, eq, matched_pair h.1 ha⟩

theorem unique_beat {d : Duration} {b u : Voice} {t : Tree} {ref : Attack → NoteRef}
    (h : SameInput d b u t ref) (r : Reading u) {m : Meter} (hp : PrefersMeter m t)
    (strong : ∀ a ∈ t.surface, ref a = r.background.head →
      ∀ x ∈ t.surface, x ≠ a → m.strength x.tick < m.strength a.tick) : projects r t ref := by
  obtain ⟨a, ha, eq, _⟩ := retained_attack h r
  have e : t.head = a := by
    by_contra ne
    exact (strong a ha eq _ t.head_mem_surface ne).not_ge (hp t (whole_span t) a ha)
  rw [projects_iff, e, eq]

theorem singleton {d : Duration} {b u : Voice} {t : Tree} {ref : Attack → NoteRef}
    (h : SameInput d b u t ref) (r : Reading u) (small : t.surface.length ≤ 1) :
    projects r t ref := by
  obtain ⟨a, ha, eq, _⟩ := retained_attack h r
  have head := t.head_mem_surface
  generalize t.surface = xs at small ha head
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · cases ha
  · rw [List.mem_singleton] at ha head
    rw [projects_iff, ← eq, ha, head]
  · simp at small

theorem pair_rigid {a b : NoteRef} (diff : a.pitch ≠ b.pitch) (s : HeadSide)
    {t : IndexedMelody} (h : IndexedReduces (.join s (.event a) (.event b)) t) :
    t = .join s (.event a) (.event b) := by
  cases h with
  | refl => rfl
  | cons step _ =>
    cases step with
    | repetition _ same => exact (diff same).elim
    | left _ _ inner => cases inner
    | right _ _ inner => cases inner

namespace Example
private def x : Attack := ⟨0,1,⟨.C,0,3⟩,⟨.E,0,4⟩,0⟩
private def y : Attack := { x with tick := 1 }
private def voice (p : SpelledPitch) : Voice := ⟨[.note p 1,.note p 1]⟩
private def ref (a : Attack) : NoteRef := ⟨a.tick,a.melody⟩
private def t (s : HeadSide) : Tree := .join s (.event x) (.event y)
private def meter := Meter.duple .pulse
private def r : Reading (voice x.melody) :=
  ⟨mark ref (t .right), [], .event (ref y), rfl,
   .finish (.cons (.repetition .right (a := ref x) (b := ref y) rfl) (.refl _))⟩

theorem two_attacks :
    SameInput 1 (voice x.bass) (voice x.melody) (t .left) ref ∧
    TimeSpan meter (.block x [y]) (t .left) ∧ TimeSpan meter (.block x [y]) (t .right) ∧
    PrefersMeter meter (t .left) ∧ ¬ PrefersMeter meter (t .right) ∧
    ¬ projects r (t .left) ref ∧ projects r (t .right) ref := by
  simp only [projects_iff]
  decide +kernel

private def z : Attack := { y with melody := ⟨.F,0,4⟩ }
private def pair : Tree := .join .left (.event x) (.event z)

theorem two_pitches :
    SameInput 1 (voice x.bass) ⟨[.note x.melody 1,.note z.melody 1]⟩ pair ref ∧
    TimeSpan meter (.block x [z]) pair ∧ PrefersMeter meter pair ∧
    ¬IndexedReduces (mark ref pair) (.event (ref pair.head)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have eq := pair_rigid (a := ref x) (b := ref z) (by decide) .left h
  cases eq

end Example
end Musiclib.Syntax.Analysis.Comparison
