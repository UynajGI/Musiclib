import Syntax.Phrase.Motive

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

inductive Cadence where
  | half | imperfect | perfect
  deriving DecidableEq, Repr

structure Passage where
  upper : Voice
  bass : Voice
  deriving DecidableEq

namespace Passage

def score (p : Passage) : Score := ⟨[p.upper,p.bass]⟩

def append (p q : Passage) : Passage := ⟨join p.upper q.upper, join p.bass q.bass⟩

def concatenate (ps : List Passage) : Passage := ps.foldr append ⟨⟨[]⟩,⟨[]⟩⟩

def aligned (p : Passage) : Bool :=
  sounded p.upper && sounded p.bass && rhythm p.upper == rhythm p.bass &&
    ((pitches p.upper).zip (pitches p.bass)).all fun pair ↦
      decide (pair.2.chromatic < pair.1.chromatic)

theorem aligned_span (p : Passage) (h : p.aligned = true) : span p.upper = span p.bass := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq] at h
  exact congrArg (fun xs : List Duration ↦ xs.sum) h.1.2

def tonicSonority (k u b : SpelledPitch) : Bool :=
  relative k b == (0,0) && [(0,0),(2,4),(4,7)].contains (relative k u)

def dominantSonority (k u b : SpelledPitch) : Bool :=
  relative k b == (4,7) && [(4,7),(6,11),(1,2)].contains (relative k u)

def opens (p : Passage) (k : SpelledPitch) : Bool :=
  match pitches p.upper, pitches p.bass with
  | u :: _, b :: _ => tonicSonority k u b
  | _, _ => false

def cadence? (p : Passage) (k : SpelledPitch) : Option Cadence :=
  if !p.aligned then none else
  match (pitches p.upper).reverse, (pitches p.bass).reverse with
  | v :: u :: _, c :: b :: _ =>
    if dominantSonority k v c && relative k b != (4,7) then some .half
    else if dominantSonority k u b && tonicSonority k v c then
      if relative k v == (0,0) then some .perfect else some .imperfect
    else none
  | _, _ => none

end Passage

structure Idea where
  cells : List Passage

def Idea.body (i : Idea) : Passage := Passage.concatenate i.cells

def Idea.valid (i : Idea) : Bool := !i.cells.isEmpty && i.cells.all Passage.aligned

structure Subphrase where
  ideas : List Idea

def Subphrase.body (s : Subphrase) : Passage := Passage.concatenate (s.ideas.map Idea.body)

def Subphrase.valid (s : Subphrase) : Bool := !s.ideas.isEmpty && s.ideas.all Idea.valid

structure ParsedPhrase where
  groups : List Subphrase

def ParsedPhrase.body (p : ParsedPhrase) : Passage :=
  Passage.concatenate (p.groups.map Subphrase.body)

def ParsedPhrase.valid (p : ParsedPhrase) : Bool :=
  !p.groups.isEmpty && p.groups.all Subphrase.valid

def relatedIdeas (i j : Idea) : Bool :=
  let a := i.body.upper
  let b := j.body.upper
  material a && material b && contour a == contour b && rhythm a == rhythm b

def presentation (k : SpelledPitch) (a b : Idea) : Bool :=
  a.valid && b.valid && relatedIdeas a b && a.body.opens k &&
    match (pitches b.body.bass).getLast? with
    | some p => relative k p == (0,0)
    | none => false

def fragmentation (model : Idea) (s : Subphrase) : Bool :=
  match s.ideas with
  | a :: b :: _ => decide (span a.body.upper < span model.body.upper ∧
      span b.body.upper < span model.body.upper)
  | _ => false

def continuation (model : Idea) (s : Subphrase) : Bool :=
  s.valid && (fragmentation model s || s.ideas.any fun i ↦
    decide (span i.body.upper = span model.body.upper ∧
      model.body.upper.events.length < i.body.upper.events.length))

def sentence (k : SpelledPitch) (p : ParsedPhrase) : Bool :=
  match p.groups with
  | [⟨[a,b]⟩, s] => presentation k a b && continuation a s && (s.body.cadence? k).isSome
  | _ => false

def parallelPeriod (k : SpelledPitch) (antecedent consequent : ParsedPhrase) : Bool :=
  antecedent.valid && consequent.valid &&
    match antecedent.groups, consequent.groups with
    | [⟨[a,b]⟩], [⟨[c,d]⟩] =>
      a.body.opens k && c.body.opens k && relatedIdeas a c &&
      !relatedIdeas a b && !relatedIdeas c d &&
      [some Cadence.half, some Cadence.imperfect].contains (antecedent.body.cadence? k) &&
      consequent.body.cadence? k == some Cadence.perfect
    | _, _ => false

structure Insertion where
  before : Passage
  extra : Passage
  after : Passage

namespace Insertion

def short (i : Insertion) : Passage := i.before.append i.after

def long (i : Insertion) : Passage := (i.before.append i.extra).append i.after

def internal (i : Insertion) (k : SpelledPitch) : Bool :=
  i.before.aligned && i.extra.aligned && i.after.aligned &&
    decide (0 < span i.extra.upper) && (i.after.cadence? k).isSome

def expansion (i : Insertion) (k : SpelledPitch) (model actual : Passage) : Bool :=
  i.internal k && model == i.short && actual == i.long

def contraction (i : Insertion) (k : SpelledPitch) (model actual : Passage) : Bool :=
  i.expansion k actual model

theorem span_long (i : Insertion) :
    span i.long.upper = span i.short.upper + span i.extra.upper := by
  simp only [long, short, Passage.append, span_join]
  rw [add_right_comm]

theorem longer (i : Insertion) (k : SpelledPitch) (h : i.internal k = true) :
    span i.short.upper < span i.long.upper := by
  simp only [internal, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [span_long]
  exact lt_add_of_pos_right _ h.1.2

end Insertion

def postCadential (k : SpelledPitch) (p extra : Passage) : Bool :=
  (p.cadence? k).isSome && extra.aligned && extra.opens k

section
private def k : SpelledPitch := ⟨.C,0,4⟩
private def pair (u b : Letter) (d : Duration) : Passage :=
  ⟨⟨[.note ⟨u,0,4⟩ d]⟩,⟨[.note ⟨b,0,3⟩ d]⟩⟩
private def basic : Idea := ⟨[pair .C .C 1, pair .E .C 1]⟩
private def halfClose : Idea := ⟨[pair .F .F 1, pair .D .G 1]⟩
private def fullClose : Idea := ⟨[pair .D .G 1, pair .C .C 1]⟩
private def antecedentExample : ParsedPhrase := ⟨[⟨[basic,halfClose]⟩]⟩
private def answer : ParsedPhrase := ⟨[⟨[basic,fullClose]⟩]⟩
private def finalGroup : Subphrase := ⟨[⟨[pair .G .C 1]⟩, ⟨[pair .F .F 1]⟩, fullClose]⟩
private def model : ParsedPhrase := ⟨[⟨[basic,basic]⟩, finalGroup]⟩
private def extra : Insertion := ⟨basic.body, halfClose.body, fullClose.body⟩

example : span model.body.upper = 8 ∧ sentence k model = true ∧
    sentence k ⟨[⟨[basic,halfClose]⟩, finalGroup]⟩ = false := by decide +kernel

example : antecedentExample.body.cadence? k = some .half ∧
    answer.body.cadence? k = some .perfect ∧ parallelPeriod k antecedentExample answer = true ∧
    parallelPeriod k answer antecedentExample = false := by
  decide +kernel

example : extra.expansion k answer.body extra.long = true ∧
    extra.contraction k extra.long answer.body = true ∧
    extra.contraction k answer.body extra.long = false := by decide +kernel
end

end Musiclib.Syntax.Phrase
