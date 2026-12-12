import Core.Time
import Math.Global.Maqam

namespace Musiclib.Syntax.Traditions.Modal

open Musiclib.Core Musiclib.Global.Maqam

structure Note (g : Grid) where
  height : ℤ
  duration : Duration

abbrev Phrase (g : Grid) := List (Note g)

variable {g : Grid}

def shift (d : ℤ) (p : Phrase g) : Phrase g :=
  p.map fun n ↦ ⟨n.height + d, n.duration⟩

def relative (tonic : ℤ) (p : Phrase g) : Phrase g := shift (-tonic) p

theorem shift_shift (a b : ℤ) (p : Phrase g) :
    shift b (shift a p) = shift (a + b) p := by
  simp [shift, List.map_map, Function.comp_def, add_assoc]

@[simp] theorem relative_shift (tonic d : ℤ) (p : Phrase g) :
    relative (tonic + d) (shift d p) = relative tonic p := by
  unfold relative
  rw [shift_shift, show d + -(tonic + d) = -tonic by omega]

def heights (p : Phrase g) : List ℤ := p.map Note.height

def classes (p : Phrase g) : List (PC g) := p.map (fun n ↦ (n.height : PC g))

def timed (p : Phrase g) : Bool := p.all fun n ↦ decide (0 < n.duration)

def weight (h : ℤ) (p : Phrase g) : Duration :=
  ((p.filter fun n ↦ decide (n.height = h)).map Note.duration).sum

def focus (h : ℤ) (p : Phrase g) : Bool :=
  decide (h ∈ heights p) && (heights p).all fun k ↦ decide (k = h ∨ weight k p < weight h p)

theorem focus_unique {a b : ℤ} {p : Phrase g} (ha : focus a p = true) (hb : focus b p = true) :
    a = b := by
  simp only [focus, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha hb
  by_contra h
  exact lt_asymm ((hb.2 a ha.1).resolve_left h) ((ha.2 b hb.1).resolve_left (Ne.symm h))

end Musiclib.Syntax.Traditions.Modal
