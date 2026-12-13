import Syntax.Phrase.Transform
import Mathlib.Data.Fintype.Prod

namespace Musiclib.Syntax.Phrase.Motive
open Musiclib.Core Musiclib.Syntax.Fugue Musiclib.Syntax.Polyphony

theorem empty (g : Transform) : act g [] = [] := by simp [act,order]

theorem fixed_rate (g : Transform) (s : Subject) (h : 0 < elapsed s) (eq : act g s = s) :
    g.rate = 1 := by
  apply mul_right_cancel₀ h.ne'
  rw [← total,eq,one_mul]

def candidate (x : Tone) (s : Subject) (flags : Bool × Bool) : Transform :=
  let i := source flags.1 (x :: s).length 0
  let y := (x :: s)[i]'(valid_source _ (by simp))
  ⟨flags.1,flags.2,Interval.between (mirror flags.2 y.1) x.1,1,by decide⟩

theorem forced (g : Transform) (x : Tone) (s : Subject) (h : 0 < elapsed (x :: s))
    (eq : act g (x :: s) = x :: s) : candidate x s (g.backward,g.reflected) = g := by
  have rate := fixed_rate g _ h eq
  have hp := position g (x :: s) 0 (by simp)
  have h0 := congrArg (fun l : Subject ↦ l[0]?) eq
  have hlen : 0 < (act g (x :: s)).length := by simp [size]
  change (act g (x :: s))[0]? = some x at h0
  rw [List.getElem?_eq_getElem hlen,hp] at h0
  have first := congrArg Prod.fst (Option.some.inj h0).symm
  let i := source g.backward (x :: s).length 0
  let y := (x :: s)[i]'(valid_source _ (by simp))
  change x.1 = g.shift.applyTo (mirror g.reflected y.1) at first
  have hi : Interval.between (mirror g.reflected y.1) x.1 = g.shift := by
    rw [first,Interval.between_applyTo]
  change (⟨g.backward,g.reflected,Interval.between (mirror g.reflected y.1) x.1,1,
    by decide⟩ : Transform) = g
  rw [hi]
  obtain ⟨b,r,j,k,hk⟩ := g
  change k = 1 at rate
  subst k
  rfl

def candidates (x : Tone) (s : Subject) : Finset Transform :=
  (Finset.univ : Finset (Bool × Bool)).image (candidate x s)

def stabilizer (x : Tone) (s : Subject) :=
  (candidates x s).filter fun g ↦ act g (x :: s) = x :: s

theorem mem_stabilizer (x : Tone) (s : Subject) (h : 0 < elapsed (x :: s)) (g : Transform) :
    g ∈ stabilizer x s ↔ act g (x :: s) = x :: s := by
  rw [stabilizer,Finset.mem_filter]
  exact ⟨And.right,fun eq ↦ ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,forced g x s h eq⟩,eq⟩⟩

theorem at_most_four (x : Tone) (s : Subject) : (stabilizer x s).card ≤ 4 := by
  have sub : stabilizer x s ⊆ candidates x s := Finset.filter_subset _ _
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by decide +kernel))

theorem closed (x : Tone) (s : Subject) (h : 0 < elapsed (x :: s))
    (g f : Transform) (hg : g ∈ stabilizer x s) (hf : f ∈ stabilizer x s) :
    follow g f ∈ stabilizer x s ∧ undo g ∈ stabilizer x s := by
  simp only [mem_stabilizer x s h] at hg hf ⊢
  have hi := (inverse g (x :: s)).1
  rw [hg] at hi
  exact ⟨(composition g f _).trans (by rw [hg,hf]),hi⟩

theorem sizes :
    let c : Tone := (⟨.C,0,4⟩,1)
    let d : SpelledPitch := ⟨.D,0,4⟩
    (stabilizer c []).card = 4 ∧ (stabilizer c [(d,1)]).card = 2 ∧
      (stabilizer c [(d,2)]).card = 1 := by decide +kernel

end Musiclib.Syntax.Phrase.Motive
