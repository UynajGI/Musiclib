import Syntax.Phrase.Motive
import Syntax.Polyphony.ProportionalCanon
import Mathlib.Algebra.Order.Field.Rat

namespace Musiclib.Syntax.Phrase.Motive
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Polyphony

abbrev Tone := SpelledPitch × Duration

structure Transform where
  backward : Bool
  reflected : Bool
  shift : Interval
  rate : Duration
  positive : 0 < rate
  deriving DecidableEq

def sign (b : Bool) (x : ℤ) := if b then -x else x

def mirror (b : Bool) (p : SpelledPitch) :=
  SpelledPitch.ofCoordinates (sign b p.diatonic) (sign b p.chromatic)

def order (b : Bool) (s : Subject) := if b then s.reverse else s

def atNote (g : Transform) (x : Tone) : Tone :=
  (g.shift.applyTo (mirror g.reflected x.1), g.rate * x.2)

def act (g : Transform) (s : Subject) := (order g.backward s).map (atNote g)

theorem size (g : Transform) (s : Subject) : (act g s).length = s.length := by
  simp only [act,List.length_map]
  cases g.backward <;> simp [order]

def source (b : Bool) (n i : ℕ) := if b then n - 1 - i else i

theorem valid_source (b : Bool) {n i : ℕ} (hi : i < n) : source b n i < n := by
  unfold source
  split <;> omega

theorem position (g : Transform) (s : Subject) (i : ℕ) (hi : i < s.length) :
    (act g s)[i]'(by rwa [size]) =
      atNote g (s[source g.backward s.length i]'(valid_source _ hi)) := by
  unfold act
  rw [List.getElem_map]
  by_cases h : g.backward = true <;> simp [order,source,h,List.getElem_reverse]

def follow (g h : Transform) : Transform where
  backward := decide (g.backward ≠ h.backward)
  reflected := decide (g.reflected ≠ h.reflected)
  shift := ⟨sign h.reflected g.shift.diatonic + h.shift.diatonic,
    sign h.reflected g.shift.chromatic + h.shift.chromatic⟩
  rate := h.rate * g.rate
  positive := mul_pos h.positive g.positive

def undo (g : Transform) : Transform where
  backward := g.backward
  reflected := g.reflected
  shift := ⟨-sign g.reflected g.shift.diatonic,-sign g.reflected g.shift.chromatic⟩
  rate := g.rate⁻¹
  positive := inv_pos.mpr g.positive

theorem note_follow (g h : Transform) (x : Tone) :
    atNote (follow g h) x = atNote h (atNote g x) := by
  refine Prod.ext ?_ (mul_assoc _ _ _)
  apply SpelledPitch.ext_coordinates <;>
    simp only [atNote,follow,mirror,Interval.applyTo,SpelledPitch.diatonic_ofCoordinates,
      SpelledPitch.chromatic_ofCoordinates] <;>
    cases g.reflected <;> cases h.reflected <;> simp [sign] <;> omega

theorem composition (g h : Transform) (s : Subject) :
    act (follow g h) s = act h (act g s) := by
  have eq : atNote (follow g h) = atNote h ∘ atNote g := funext (note_follow g h)
  simp only [act,eq,show (follow g h).backward = decide (g.backward ≠ h.backward) from rfl]
  cases g.backward <;> cases h.backward <;> simp [order,List.map_map]

def identity : Transform := ⟨false,false,⟨0,0⟩,1,by decide⟩

theorem act_identity (s : Subject) : act identity s = s := by
  have h : atNote identity = id := by
    funext x
    simp [atNote,identity,mirror,sign,Interval.applyTo]
  rw [act,h,List.map_id]
  rfl

theorem inverse (g : Transform) (s : Subject) :
    act (undo g) (act g s) = s ∧ act g (act (undo g) s) = s := by
  have left : follow g (undo g) = identity := by
    simp [follow,undo,identity,inv_mul_cancel₀ g.positive.ne']
  have right : follow (undo g) g = identity := by
    by_cases h : g.reflected = true <;>
      simp [follow,undo,identity,mul_inv_cancel₀ g.positive.ne',sign,h]
  rw [← composition,← composition,left,right,act_identity]
  exact ⟨rfl,rfl⟩

def direct (i : Interval) (k : Duration) (hk : 0 < k) : Transform := ⟨false,false,i,k,hk⟩

theorem sequence (s : Subject) (i : Interval) (k : Duration) (hk : 0 < k) :
    act (direct i k hk) s = scaleTime k (transpose i s) := by
  simp [act,direct,order,atNote,mirror,sign,scaleTime,transpose,remapPitch,Function.comp_def]

theorem inversion (s : Subject) (p : SpelledPitch) :
    act ⟨false,true,⟨2*p.diatonic,2*p.chromatic⟩,1,by decide⟩ s = invert p s := by
  unfold act invert remapPitch
  apply List.map_inj_left.mpr
  intro x _
  refine Prod.ext ?_ (one_mul _)
  apply SpelledPitch.ext_coordinates <;> simp [atNote,Interval.applyTo,mirror,sign] <;> omega

theorem total (g : Transform) (s : Subject) : elapsed (act g s) = g.rate * elapsed s := by
  have a : act g s = scaleTime g.rate
      (remapPitch (fun p ↦ g.shift.applyTo (mirror g.reflected p)) (order g.backward s)) := by
    simp [act,atNote,scaleTime,remapPitch,Function.comp_def]
  rw [a,Canon.scale_elapsed,remap_elapsed]
  unfold order
  split
  · exact congrArg (g.rate * ·) (Canon.reverse_elapsed s)
  rfl

end Musiclib.Syntax.Phrase.Motive
