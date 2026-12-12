import Syntax.Phrase.Melody

namespace Musiclib.Syntax.Phrase
open Musiclib.Core

inductive Ornament where
  | trill | upperMordent | lowerMordent | turn | invertedTurn
  | appoggiatura | dottedAppoggiatura | shortGrace
  deriving DecidableEq, Repr

namespace Ornament

def above (p q : SpelledPitch) : Bool :=
  decide (q.diatonic = p.diatonic + 1 ∧ q.chromatic - p.chromatic ∈ [1,2])

def neighboring (p q : SpelledPitch) : Bool := above p q || above q p

def alternates (a b : SpelledPitch) : List SpelledPitch → Bool
  | [] => true
  | p :: ps => p == a && alternates b a ps

def pattern (principal : SpelledPitch) : Ornament → List SpelledPitch → Bool
  | .trill, a :: b :: c :: d :: ps =>
    ((a == principal && above a b) || (b == principal && above b a)) &&
      alternates a b (c :: d :: ps)
  | .upperMordent, [a,b,c] => a == principal && above a b && c == principal
  | .lowerMordent, [a,b,c] => a == principal && above b a && c == principal
  | .turn, [a,b,c,d] => above principal a && b == principal && above c principal && d == principal
  | .invertedTurn, [a,b,c,d] =>
    above a principal && b == principal && above principal c && d == principal
  | .appoggiatura, [a,b] | .dottedAppoggiatura, [a,b] | .shortGrace, [a,b] =>
    neighboring principal a && b == principal
  | _, _ => false

def timing : Ornament → List Duration → Bool
  | .appoggiatura, [a,b] => a == b
  | .dottedAppoggiatura, [a,b] => a == b + b
  | .shortGrace, [a,b] => decide (a < b)
  | .appoggiatura, _ | .dottedAppoggiatura, _ | .shortGrace, _ => false
  | _, _ => true

def fits (kind : Ornament) (written : Event) (played : Voice) : Bool :=
  match written with
  | .rest _ => false
  | .note p d => sounded played && pattern p kind (pitches played) &&
      timing kind (played.events.map Event.duration) && span played == d

theorem elapsed {kind : Ornament} {written : Event} {played : Voice}
    (h : kind.fits written played = true) : Voice.elapsed played.events = written.duration := by
  cases written with
  | rest d => simp [fits] at h
  | note p d =>
    simp only [fits, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

theorem unchanged_boundary {kind : Ornament} {written : Event} {played : Voice}
    (h : kind.fits written played = true) (before after : List Event) :
    Voice.elapsed (before ++ played.events ++ after) =
      Voice.elapsed (before ++ [written] ++ after) := by
  simp only [Voice.elapsed_append, elapsed h]
  simp [Voice.elapsed]

theorem dotted_share {p q : SpelledPitch} {d a b : Duration}
    (h : dottedAppoggiatura.fits (.note p d) ⟨[.note q a, .note p b]⟩ = true) :
    a = b + b ∧ d = b + b + b := by
  have ht : a + b = d := by simpa [Voice.elapsed, Event.duration] using elapsed h
  simp only [fits, List.map_cons, List.map_nil, Event.duration, timing,
    Bool.and_eq_true, beq_iff_eq] at h
  have ha : a = b + b := h.1.2
  exact ⟨ha, by rw [← ht, ha]⟩

section
private def p : SpelledPitch := ⟨.E,0,4⟩
private def u : SpelledPitch := ⟨.F,0,4⟩
private def l : SpelledPitch := ⟨.D,0,4⟩
private def equalNotes (xs : List SpelledPitch) : Voice := ⟨xs.map fun x ↦ .note x 1⟩

example : trill.fits (.note p 5) (equalNotes [p,u,p,u,p]) = true ∧
    trill.fits (.note p 4) (equalNotes [u,p,u,p]) = true ∧
    trill.fits (.note p 4) (equalNotes [p,u,p,l]) = false := by decide +kernel

example : turn.fits (.note p 4) (equalNotes [u,p,l,p]) = true ∧
    invertedTurn.fits (.note p 4) (equalNotes [l,p,u,p]) = true ∧
    turn.fits (.note p 3) (equalNotes [u,p,l,p]) = false := by decide +kernel

example : lowerMordent.fits (.note p 3) (equalNotes [p,l,p]) = true ∧
    upperMordent.fits (.note p 3) (equalNotes [p,u,p]) = true ∧
    upperMordent.fits (.note p 3) (equalNotes [p,l,p]) = false := by decide +kernel

example : dottedAppoggiatura.fits (.note p 3) ⟨[.note u 2, .note p 1]⟩ = true ∧
    dottedAppoggiatura.fits (.note p 3) ⟨[.note u 1, .note p 2]⟩ = false ∧
    appoggiatura.fits (.note p 2) (equalNotes [l,p]) = true ∧
    shortGrace.fits (.note p 1) ⟨[.note l (NNRat.divNat 1 8), .note p (NNRat.divNat 7 8)]⟩ = true :=
  by decide +kernel
end

end Ornament
end Musiclib.Syntax.Phrase
