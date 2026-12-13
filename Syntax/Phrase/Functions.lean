import Syntax.Phrase.Development
import Mathlib.Logic.Relation

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

namespace Passage

private theorem all_notes (v : Voice) (h : sounded v = true) :
    (pitches v).length = v.events.length := by
  have ha := (Bool.and_eq_true_iff.mp h).2
  clear h
  obtain ⟨es⟩ := v
  change (pitches ⟨es⟩).length = es.length
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | rest => simp at ha
    | note p d =>
      have len := ih (Bool.and_eq_true_iff.mp ha).2
      exact congrArg Nat.succ len

private theorem joined {v w : Voice} (h : sounded v = true) (g : sounded w = true) :
    sounded (join v w) = true := by
  simp [sounded, join] at h g ⊢
  simp [h, g]
  exact ⟨h.2, g.2⟩

private theorem append_notes (v w : Voice) : pitches (join v w) = pitches v ++ pitches w := by
  simp [pitches, join]

theorem aligned_append {p q : Passage} (h : p.aligned = true) (g : q.aligned = true) :
    (p.append q).aligned = true := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq] at h g
  have len : (pitches p.upper).length = (pitches p.bass).length := by
    rw [all_notes _ h.1.1.1, all_notes _ h.1.1.2]
    simpa [rhythm] using congrArg List.length h.1.2
  simp only [aligned, append, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨joined h.1.1.1 g.1.1.1, joined h.1.1.2 g.1.1.2⟩, ?_⟩, ?_⟩
  · simpa only [rhythm, join, List.map_append] using
      congrArg₂ (· ++ ·) h.1.2 g.1.2
  · rw [append_notes, append_notes, List.zip_append len, List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨h.2, g.2⟩

theorem cadence_append (k : SpelledPitch) {p q : Passage} (h : p.aligned = true)
    (g : q.aligned = true) (hc : (q.cadence? k).isSome = true) :
    (p.append q).cadence? k = q.cadence? k := by
  simp only [cadence?, aligned_append h g, g, Bool.not_true, Bool.false_eq_true,
    ite_false] at hc ⊢
  simp only [append, append_notes, List.reverse_append]
  generalize (pitches q.upper).reverse = us at hc ⊢
  generalize (pitches q.bass).reverse = bs at hc ⊢
  rcases us with _ | ⟨u, _ | ⟨v, us⟩⟩ <;>
    rcases bs with _ | ⟨b, _ | ⟨c, bs⟩⟩ <;> first | rfl | cases hc

end Passage

theorem Insertion.cadences (i : Insertion) (k : SpelledPitch) (h : i.internal k = true) :
    i.short.cadence? k = i.after.cadence? k ∧ i.long.cadence? k = i.after.cadence? k := by
  simp only [Insertion.internal, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, he⟩, ha⟩, _⟩, hc⟩ := h
  exact ⟨Passage.cadence_append k hb ha hc,
    Passage.cadence_append k (Passage.aligned_append hb he) ha hc⟩

inductive Rewrite (k : SpelledPitch) : Passage → Passage → Prop where
  | expand (i : Insertion) : i.internal k = true → Rewrite k i.short i.long
  | contract (i : Insertion) : i.internal k = true → Rewrite k i.long i.short

theorem rewrite_preserves {k : SpelledPitch} {p q : Passage}
    (h : Relation.ReflTransGen (Rewrite k) p q) : q.cadence? k = p.cadence? k := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    refine Eq.trans ?_ ih
    cases step with
    | expand i hi => exact (i.cadences k hi).2.trans (i.cadences k hi).1.symm
    | contract i hi => exact (i.cadences k hi).1.trans (i.cadences k hi).2.symm

theorem revision_chain {k : SpelledPitch} {p q : Passage} {edits : List (Insertion × Bool)}
    (h : revision k edits p q = true) : Relation.ReflTransGen (Rewrite k) p q := by
  induction edits generalizing p with
  | nil =>
    simp [revision] at h
    exact h ▸ Relation.ReflTransGen.refl
  | cons edit edits ih =>
    obtain ⟨i, choice⟩ := edit
    cases choice <;>
      simp only [revision, List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq,
        List.cons_append, List.cons.injEq, Bool.false_eq_true, ite_false, ite_true] at h
    · rw [h.2.1]
      exact (ih (p := i.short) (Bool.and_eq_true_iff.mpr
        ⟨h.1.2, beq_iff_eq.mpr h.2.2⟩)).head (.contract i h.1.1)
    · rw [h.2.1]
      exact (ih (p := i.long) (Bool.and_eq_true_iff.mpr
        ⟨h.1.2, beq_iff_eq.mpr h.2.2⟩)).head (.expand i h.1.1)

namespace Functions

def cadential (k : SpelledPitch) (s : Subphrase) : Bool :=
  s.valid && (s.body.cadence? k).isSome

def phrase (k : SpelledPitch) (p : ParsedPhrase) : Bool :=
  p.valid && p.body.opens k && (p.body.cadence? k).isSome

theorem sentence_or_hybrid (k : SpelledPitch) (p : ParsedPhrase)
    (h : sentence k p = true ∨ hybrid k p = true) :
    ∃ a b s, p.groups = [⟨[a,b]⟩, s] ∧ continuation a s = true ∧ cadential k s = true := by
  rcases h with h | h
  · unfold sentence at h
    split at h
    · rename_i a b s eq
      simp only [Bool.and_eq_true] at h
      exact ⟨a, b, s, eq, h.1.2, Bool.and_eq_true_iff.mpr
        ⟨(Bool.and_eq_true_iff.mp h.1.2).1, h.2⟩⟩
    · cases h
  · unfold hybrid at h
    split at h
    · rename_i a b s eq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨a, b, s, eq, h.1.2, ?_⟩
      simp [cadential, (Bool.and_eq_true_iff.mp h.1.2).1, h.2]
    · cases h

theorem disjoint (k : SpelledPitch) (p : ParsedPhrase) (h : hybrid k p = true) :
    sentence k p = false := by
  obtain ⟨a, b, s, e, _, _⟩ := sentence_or_hybrid k p (Or.inr h)
  simp only [hybrid, e, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, diff⟩, _⟩, _⟩, _⟩ := h
  have no : relatedIdeas a b = false := by simpa using diff
  simp [sentence, e, presentation, no]

inductive HybridKind where
  | first | second | third | fourth

def prolonged (k : SpelledPitch) (g : Subphrase) : Bool :=
  g.body.cadence? k == none &&
    (pitches g.body.bass).all (fun b ↦ relative k b == (0,0))

def extended (k : SpelledPitch) (a : Idea) (s : Subphrase) : Bool :=
  !continuation a s &&
    (pitches s.body.bass).map (relative k) == [(2,4),(3,5),(4,7),(0,0)]

def answer (a : Idea) (s : Subphrase) : Bool :=
  match s.ideas with
  | [c,d] => relatedIdeas a c && !relatedIdeas c d
  | _ => false

def HybridKind.fit (d : HybridKind) (k : SpelledPitch) (p : ParsedPhrase) : Bool :=
  match p.groups with
  | [g@⟨[a,b]⟩,s] =>
    let weak := [some Cadence.half,some Cadence.imperfect].contains (g.body.cadence? k)
    p.valid && a.body.opens k && !relatedIdeas a b &&
      (match d with
      | .first => weak && continuation a s
      | .second => weak && extended k a s
      | .third => prolonged k g && continuation a s
      | .fourth => prolonged k g && answer a s) && s.body.cadence? k == some Cadence.perfect
  | _ => false

theorem first_iff (k : SpelledPitch) (p : ParsedPhrase) :
    HybridKind.first.fit k p = true ↔ hybrid k p = true := by
  unfold HybridKind.fit hybrid
  split
  · rename_i a b s heq
    simp [heq, and_assoc]
  · simp

theorem excludes_sentence {d : HybridKind} {k : SpelledPitch} {p : ParsedPhrase}
    (h : d.fit k p = true) : sentence k p = false := by
  unfold HybridKind.fit at h
  split at h
  · rename_i a b s eq
    simp only [Bool.and_eq_true] at h
    have no : relatedIdeas a b = false := by simpa using h.1.1.2
    simp [sentence, eq, presentation, no]
  · cases h

namespace Example

private def k : SpelledPitch := ⟨.C,0,4⟩
private def note (u b : Letter) : Passage :=
  ⟨⟨[.note ⟨u,0,4⟩ 1]⟩, ⟨[.note ⟨b,0,3⟩ 1]⟩⟩
private def basic : Idea := ⟨[note .C .C, note .E .C]⟩
private def weak : Idea := ⟨[note .F .F, note .D .G]⟩
private def strong : Idea := ⟨[note .D .G, note .C .C]⟩
private def follow : Subphrase := ⟨[⟨[note .G .C]⟩, ⟨[note .F .F]⟩, strong]⟩

theorem grouping :
    let a : ParsedPhrase := ⟨[⟨[basic,weak]⟩]⟩
    let b : ParsedPhrase := ⟨[⟨[basic,strong]⟩]⟩
    let c : ParsedPhrase := ⟨[⟨[basic,basic]⟩,follow]⟩
    let d : ParsedPhrase := ⟨[⟨[basic,weak]⟩,follow]⟩
    phrase k a = true ∧ parallelPeriod k a b = true ∧ parallelPeriod k b a = false ∧
    sentence k c = true ∧ hybrid k c = false ∧ hybrid k d = true ∧ sentence k d = false := by
  decide +kernel

theorem hybrids :
    let ant : Subphrase := ⟨[basic,weak]⟩
    let cbi : Subphrase := ⟨[basic,⟨[note .G .C, note .E .C]⟩]⟩
    let ext : Subphrase := ⟨[⟨[note .G .E, note .F .F]⟩, strong]⟩
    let ret : Subphrase := ⟨[basic,strong]⟩
    HybridKind.first.fit k ⟨[ant,follow]⟩ = true ∧ HybridKind.first.fit k ⟨[ant,ext]⟩ = false ∧
    HybridKind.second.fit k ⟨[ant,ext]⟩ = true ∧ HybridKind.second.fit k ⟨[ant,follow]⟩ = false ∧
    HybridKind.third.fit k ⟨[cbi,follow]⟩ = true ∧ HybridKind.third.fit k ⟨[ant,follow]⟩ = false ∧
    HybridKind.fourth.fit k ⟨[cbi,ret]⟩ = true ∧ HybridKind.fourth.fit k ⟨[ant,ret]⟩ = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem endpoint :
    let i : Insertion := ⟨basic.body, weak.body, strong.body⟩
    i.internal k = true ∧ i.short.cadence? k = some .perfect ∧ i.long.cadence? k = some .perfect ∧
    (i.short.append i.extra).cadence? k = some .half ∧
    span i.long.upper = span (i.short.append i.extra).upper := by decide +kernel

end Example
end Functions
end Musiclib.Syntax.Phrase
