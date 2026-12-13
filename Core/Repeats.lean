import Core.Ties

namespace Musiclib.Core.Repeats

inductive Passage where
  | empty
  | event (e : Event)
  | seq (l r : Passage)
  | volta (body first second : Passage)

inductive Pass where
  | first | second
  deriving DecidableEq

inductive Position where
  | here
  | left (i : Position)
  | right (i : Position)
  | body (i : Position)
  | ending (pass : Pass) (i : Position)
  deriving DecidableEq

structure Visit where
  source : Position
  passes : List Pass
  event : Event
  deriving DecidableEq

def Visit.inside (f : Position → Position) (prefixes : List Pass) (x : Visit) : Visit :=
  ⟨f x.source, prefixes ++ x.passes, x.event⟩

namespace Passage

def read : Passage → Position → Option Event
  | .event e, .here => some e
  | .seq l _, .left i => l.read i
  | .seq _ r, .right i => r.read i
  | .volta b _ _, .body i => b.read i
  | .volta _ a _, .ending .first i => a.read i
  | .volta _ _ c, .ending .second i => c.read i
  | _, _ => none

def expand : Passage → List Visit
  | .empty => []
  | .event e => [⟨.here, [], e⟩]
  | .seq l r =>
    l.expand.map (Visit.inside Position.left []) ++ r.expand.map (Visit.inside Position.right [])
  | .volta b a c =>
    ((b.expand.map (Visit.inside Position.body [.first]) ++
    a.expand.map (Visit.inside (Position.ending .first) [.first])) ++
    b.expand.map (Visit.inside Position.body [.second])) ++
    c.expand.map (Visit.inside (Position.ending .second) [.second])

def count : Passage → ℕ
  | .empty => 0
  | .event _ => 1
  | .seq l r => l.count + r.count
  | .volta b a c => 2 * b.count + a.count + c.count

theorem expand_length (p : Passage) : p.expand.length = p.count := by
  induction p <;> simp_all [expand, count] <;> omega

theorem source_event (p : Passage) {v : Visit} (h : v ∈ p.expand) :
    p.read v.source = some v.event := by
  induction p generalizing v with
  | empty => cases h
  | event e =>
    rw [expand, List.mem_singleton] at h
    subst v
    rfl
  | seq l r hl hr =>
    rw [expand, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact hl hw
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact hr hw
  | volta b a c hb ha hc =>
    simp only [expand, List.mem_append, List.mem_map] at h
    rcases h with ((⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
    · exact hb hw
    · exact ha hw
    · exact hb hw
    · exact hc hw

def position (p : Passage) (i : Fin p.count) : Position :=
  (p.expand[i.val]'(by rw [expand_length]; exact i.isLt)).source

theorem read_position (p : Passage) (i : Fin p.count) :
    p.read (p.position i) = some (p.expand[i.val]'(by rw [expand_length]; exact i.isLt)).event :=
  p.source_event (List.getElem_mem _)

theorem body_twice (b a c : Passage) {v : Visit} (h : v ∈ b.expand) :
    let xs := (volta b a c).expand
    ⟨.body v.source, .first :: v.passes, v.event⟩ ∈ xs ∧
    ⟨.body v.source, .second :: v.passes, v.event⟩ ∈ xs := by
  intro xs
  simp only [xs, expand, List.mem_append]
  exact ⟨.inl (.inl (.inl (List.mem_map.mpr ⟨v, h, rfl⟩))),
    .inl (.inr (List.mem_map.mpr ⟨v, h, rfl⟩))⟩

def play (p : Passage) : List Event := p.expand.map Visit.event

theorem volta_play (b a c : Passage) :
    (volta b a c).play = b.play ++ a.play ++ b.play ++ c.play := by
  simp [play, expand, Function.comp_def, Visit.inside]

theorem tied_play {p : Passage} {xs : List Ties.Block}
    (h : xs.flatMap Ties.Block.written = p.play) (q : SpelledPitch) (t start : Duration) :
    Ties.Sounds q t start ((Ties.normalize xs).flatMap Ties.Block.written) ↔
    Ties.Sounds q t start p.play := by rw [Ties.sound_preserved, h]

theorem first_second :
    let c := Event.note ⟨.C, 0, 4⟩ 1
    let d := Event.note ⟨.D, 0, 4⟩ 1
    let e := Event.note ⟨.E, 0, 4⟩ 2
    let p := volta (.event c) (.event d) (.event e)
    p.play = [c, d, c, e] ∧ p.play ≠ [c, d, c, d] ∧
    p.expand.map Visit.source = [.body .here, .ending .first .here, .body .here,
      .ending .second .here] ∧
    p.expand.map Visit.passes = [[.first], [.first], [.second], [.second]] :=
  by decide +kernel

end Passage
end Musiclib.Core.Repeats
