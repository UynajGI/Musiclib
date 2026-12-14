import Syntax.Counterpoint.SpeciesEvidence

namespace Musiclib.Syntax.Counterpoint.Species.Cambiata
open Musiclib.Core

abbrev Third (b c : SpelledPitch) :=
  let i := Interval.between b c
  i.diatonic.natAbs = 2 ∧ i.diatonic.sign = i.chromatic.sign

abbrev Figure (dir : ℤ) (cf next a b c d e : SpelledPitch) :=
  (dir = -1 ∨ dir = 1) ∧ Stable cf a ∧ ¬ Stable cf b ∧ Stable cf c ∧ Stable next e ∧
  Step a b ∧ Third b c ∧ Step c d ∧ Step d e ∧ motion a b = dir ∧ motion b c = dir ∧
    motion c d = -dir ∧ motion d e = -dir

abbrev Onsets (l s r t u : Slice) (cf next a b c d e : SpelledPitch) :=
  Regular 4 l.cf [l,s,r,t] ∧ s.cf = l.cf ∧ r.cf = l.cf ∧ t.cf = l.cf ∧
    l.start = l.cf.start ∧ l.stop = s.start ∧ s.stop = r.start ∧ r.stop = t.start ∧
    t.stop = l.cf.stop ∧ l.cf.stop = u.cf.start ∧ u.start = u.cf.start ∧ u.cp.start = u.start ∧
    0 < l.cf.event.duration ∧ pitches l = some (cf,a) ∧ pitches s = some (cf,b) ∧
    pitches r = some (cf,c) ∧ pitches t = some (cf,d) ∧ pitches u = some (next,e)

def Licensed (l s r t u : Slice) :=
  ∃ dir cf next a b c d e, Onsets l s r t u cf next a b c d e ∧ Figure dir cf next a b c d e

theorem no_step {dir cf next a b c d e} (h : Figure dir cf next a b c d e) : ¬ Step b c := by
  have two := h.2.2.2.2.2.2.1.1
  intro hs
  exact (by decide : (2 : ℕ) ≠ 1) (two.symm.trans hs.1)

theorem no_weak {dir cf next a b c d e} (h : Figure dir cf next a b c d e)
    (s : Slice) : ¬ Weak s cf a b cf c := fun w ↦ no_step h w.2.2.2.2.2

theorem no_treatment {dir cf next a b c d e} (h : Figure dir cf next a b c d e)
    (l s r : Slice) : treatment .third l s r cf a b cf c ≠ true := by
  intro ht
  have ha := (treatment_iff _ _ _ _ _ _ _ _ _).mp ht
  rcases ha with ⟨hw, _⟩ | ⟨hw, _⟩ <;> exact no_weak h s hw

theorem two_directions :
    Figure (-1) ⟨.C,0,4⟩ ⟨.B,0,3⟩ ⟨.C,0,5⟩ ⟨.B,0,4⟩ ⟨.G,0,4⟩ ⟨.A,0,4⟩ ⟨.B,0,4⟩ ∧
    Figure 1 ⟨.C,0,4⟩ ⟨.D,0,4⟩ ⟨.C,0,3⟩ ⟨.D,0,3⟩ ⟨.F,0,3⟩ ⟨.E,0,3⟩ ⟨.D,0,3⟩ := by
  simp only [Figure, ← consonant_iff, ← step_iff, Third]
  repeat' apply And.intro
  all_goals decide +kernel

end Musiclib.Syntax.Counterpoint.Species.Cambiata
