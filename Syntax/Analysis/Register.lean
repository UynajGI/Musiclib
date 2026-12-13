import Syntax.Analysis.Continuity
import Math.Observation
import Mathlib.Logic.Relation

namespace Musiclib.Syntax.Analysis.Register
open Musiclib.Core Musiclib.Syntax.Schenker Musiclib.Syntax.Schenker.SATB
open Continuity Hierarchy Musiclib.Math.Observation

abbrev Shift (a b : Frame) (i : Fin 4) :=
  i ≠ 3 ∧ Transfer a b i ∧ ∀ j, j ≠ i → (a.part j).pitch = (b.part j).pitch

abbrev Coupling (a b c : Frame) (i : Fin 4) :=
  Shift a b i ∧ Shift b c i ∧ (a.part i).pitch = (c.part i).pitch

abbrev Dominant (k : Key) (f : Frame) :=
  (f.part 3).pitch.pitchClass = k.tonic.pitchClass + 7 ∧
  (f.part 1).pitch.pitchClass = k.tonic.pitchClass + 11 ∧
  ((f.part 2).pitch.pitchClass = k.tonic.pitchClass + 7 ∨
    (f.part 2).pitch.pitchClass = k.tonic.pitchClass + 5)

abbrev Descent (k : Key) (a b c : Frame) :=
  [(a.part 0).pitch, (b.part 0).pitch, (c.part 0).pitch] = degrees k .third ∧
    BassLine k [(a.part 3).pitch, (b.part 3).pitch, (c.part 3).pitch] ∧ Dominant k b

abbrev Interruption (k : Key) (a b c d e : Frame) :=
  (a.part 0).pitch = (c.part 0).pitch ∧ (b.part 0).pitch = (d.part 0).pitch ∧
    (a.part 3).pitch = k.tonic ∧ Dominant k b ∧ Descent k c d e

inductive Contract : List Frame → List Frame → Prop where
  | keepLeft {a b i} : Shift a b i → Contract [a,b] [a]
  | keepRight {a b i} : Shift a b i → Contract [a,b] [b]
  | coupling {a b c i} : Coupling a b c i → Contract [a,b,c] [a,c]
  | unfolding {a b c i j} : Unfolding a b c i j → (∀ t, t ≠ i → Held a b c t) →
      Contract [a,b,c] [a,c]
  | sustain {a b c} : Sustained a b c → Contract [a,b,c] [a,c]
  | interrupt {k a b c d e} : Interruption k a b c d e → Contract [a,b,c,d,e] [c,d,e]
  | triad {a b c : Frame} {i} :
      Arpeggiation (a.part i).pitch (b.part i).pitch (c.part i).pitch →
      (∀ t, t ≠ i → Held a b c t) → Contract [a,b,c] [a,c]
  | motion {a b c} : Rewrite a b c → Contract [a,b,c] [a,c]

theorem Contract.retained {xs ys : List Frame} (h : Contract xs ys) : ys.Sublist xs := by
  cases h with
  | keepLeft => exact .cons_cons _ (List.nil_sublist _)
  | keepRight => exact .cons _ (.refl _)
  | interrupt => exact .cons _ (.cons _ (.refl _))
  | coupling | unfolding | sustain | triad | motion => exact .cons_cons _ (.cons _ (.refl _))

inductive Step : List Frame → List Frame → Prop where
  | replace (pre post : List Frame) {xs ys} : Contract xs ys →
      Step (pre ++ xs ++ post) (pre ++ ys ++ post)
  | layers {xs levels ys} : Continuity.Layers xs levels ys → Step xs ys

abbrev Chain := Relation.ReflTransGen Step

theorem retained {xs ys} (h : Chain xs ys) : ys.Sublist xs := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih =>
    refine List.Sublist.trans ?_ ih
    cases step with
    | replace pre post rule => exact (rule.retained.append_left pre).append_right post
    | layers hs => exact hs.retained

def supports (xs : List Frame) (i : Fin 4) := xs.map fun a ↦ (a.part i, a.part 3)

theorem support_order {xs ys} (h : Chain xs ys) (i : Fin 4) :
    (supports ys i).Sublist (supports xs i) := (retained h).map _

theorem origin {s : Score} {xs ys} (fg : Foreground s xs) (h : Chain xs ys) :
    ys.Pairwise (fun a b ↦ a.stop ≤ b.start) ∧ ∀ f ∈ ys, Sync s f :=
  ⟨fg.2.2.2.1.sublist (retained h), fun f hf ↦ fg.2.2.1 f ((retained h).subset hf)⟩

theorem structural_support {s : Score} {xs ys} (fg : Foreground s xs) (h : Chain xs ys)
    {k : Key} {a b c : Frame} (desc : Descent k a b c) (hit : [a,b,c].Sublist ys) :
    [a,b,c].Sublist xs ∧ Sync s a ∧ Sync s b ∧ Sync s c ∧
    BassLine k [(a.part 3).pitch, (b.part 3).pitch, (c.part 3).pitch] := by
  have sync := (origin fg h).2
  exact ⟨hit.trans (retained h), sync a (hit.subset (by simp)), sync b (hit.subset (by simp)),
    sync c (hit.subset (by simp)), desc.2.1⟩

def spelling (p : SpelledPitch) := (p.letter, p.alter)

theorem decode_iff {X : Type} (p : X → SpelledPitch) :
    (∃! f, Factors (spelling ∘ p) p f) ↔
      ∀ x y, spelling (p x) = spelling (p y) → (p x).octave = (p y).octave := by
  rw [unique_factor_iff]
  constructor
  · intro h x y e
    exact congrArg SpelledPitch.octave (h x y e)
  intro h x y e
  have oct := h x y e
  change spelling (p x) = spelling (p y) at e
  generalize p x = a at e oct ⊢
  generalize p y = b at e oct ⊢
  obtain ⟨l,u,r⟩ := a
  obtain ⟨m,v,s⟩ := b
  simp [spelling] at e oct ⊢
  exact ⟨e.1, e.2, oct⟩

theorem fixed {X : Type} (p : X → SpelledPitch) (reg : Letter × ℤ → ℤ)
    (h : ∀ x, (p x).octave = reg (spelling (p x))) : ∃! f, Factors (spelling ∘ p) p f :=
  (decode_iff p).mpr fun x y e ↦ by rw [h x, h y, e]

theorem transfer_loss {X : Type} (a : X → Frame) (i : Fin 4) {x y : X}
    (h : Transfer (a x) (a y) i) :
    let p := fun z ↦ ((a z).part i).pitch
    ¬ ∃! f, Factors (spelling ∘ p) p f := by
  intro p unique
  exact h.2.2 ((decode_iff p).mp unique x y (Prod.ext h.1 h.2.1))

namespace Example
open Continuity.Study

theorem two_registers :
    Foreground score [f 0,f 1,f 2,f 3,f 4] ∧
    Chain [f 0,f 1,f 2,f 3,f 4] [f 0,f 1,f 2,f 4] ∧
    Chain [f 0,f 1,f 2,f 3,f 4] [f 0,f 1,f 3,f 4] ∧
    spelling ((f 2).part 2).pitch = spelling ((f 3).part 2).pitch ∧
    ((f 2).part 2).pitch ≠ ((f 3).part 2).pitch ∧
    ((f 2).part 2).index ≠ ((f 3).part 2).index := by
  have h : Shift (f 2) (f 3) 2 := by decide +kernel
  exact ⟨foreground, .single (.replace [f 0,f 1] [f 4] (.keepLeft h)),
    .single (.replace [f 0,f 1] [f 4] (.keepRight h)), by decide, by decide, by decide⟩

theorem paired : Coupling (f 2) (f 3) (f 4) 2 ∧ ¬ Coupling (f 2) (f 3) (f 4) 1 ∧
    Unfolding (f 0) (f 1) (f 2) 0 1 ∧ ¬ Unfolding (f 0) (f 1) (f 2) 0 2 := by
  decide +kernel

private def c : Key := ⟨⟨.C,0,3⟩,.major⟩
private def chord (n : ℕ) (ps : Fin 4 → SpelledPitch) : Frame :=
  ⟨n,n+1,fun i ↦ ⟨n,ps i⟩⟩
private def tonic (n : ℕ) (u : Letter) :=
  chord n ![⟨u,0,4⟩,⟨.G,0,3⟩,⟨.E,0,3⟩,⟨.C,0,3⟩]
private def fifth (n : ℕ) (v : Letter) :=
  chord n ![⟨.D,0,4⟩,⟨v,0,3⟩,⟨.G,0,3⟩,⟨.G,0,2⟩]

theorem interrupted :
    Interruption c (tonic 0 .E) (fifth 1 .B) (tonic 2 .E) (fifth 3 .B) (tonic 4 .C) ∧
    ¬ Interruption c (tonic 0 .E) (fifth 1 .A) (tonic 2 .E) (fifth 3 .B) (tonic 4 .C) := by
  decide +kernel

end Example
end Musiclib.Syntax.Analysis.Register
