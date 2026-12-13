import Math.Expectation.Inference

noncomputable section
namespace Musiclib.Cognition.InfoTheory
open Musiclib.Expectation.Inference

variable {Ω A B C : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]

def given (p : Distribution Ω) (x : Ω → A) (y : Ω → B) :=
  conditionalEntropy (joint p x y) Prod.snd

theorem given_chain (p : Distribution Ω) (x : Ω → A) (y : Ω → B) :
    entropy (joint p x y) = entropy (p.push y) + given p x y := by
  have snd : (joint p x y).push Prod.snd = p.push y :=
    Distribution.ext (p.push_comp (fun i ↦ (x i, y i)) Prod.snd)
  unfold given
  rw [← snd]
  exact entropy_chain _ _

theorem given_nonneg (p : Distribution Ω) (x : Ω → A) (y : Ω → B) : 0 ≤ given p x y := by
  have e := entropy_chain (joint p x y) Prod.snd
  have le := entropy_projection (joint p x y) Prod.snd
  unfold given
  linarith

theorem given_zero_iff (p : Distribution Ω) (x : Ω → A) (y : Ω → B) :
    given p x y = 0 ↔ ∀ i j, 0 < p.prob i → 0 < p.prob j → y i = y j → x i = x j := by
  rw [given, lossless_iff]
  constructor
  · intro h i j hi hj eq
    have pos (k : Ω) (hk : 0 < p.prob k) : 0 < (joint p x y).prob (x k, y k) :=
      hk.trans_le (p.le_push (fun a ↦ (x a, y a)) k)
    exact congrArg Prod.fst (h _ _ (pos i hi) (pos j hj) eq)
  intro h a b ha hb eq
  obtain ⟨i, rfl, hi⟩ := (p.push_pos (fun k ↦ (x k, y k)) a).mp ha
  obtain ⟨j, rfl, hj⟩ := (p.push_pos (fun k ↦ (x k, y k)) b).mp hb
  exact Prod.ext (h i j hi hj eq) eq

theorem conditional_chain (p : Distribution Ω) (x : Ω → A) (y : Ω → B) (z : Ω → C) :
    given p (fun i ↦ (x i, y i)) z = given p x (fun i ↦ (y i, z i)) + given p y z := by
  let f := fun i ↦ ((x i, y i), z i)
  let e := Equiv.prodAssoc A B C
  have assoc : ((p.push f).push e) = joint p x (fun i ↦ (y i, z i)) :=
    Distribution.ext (p.push_comp f e)
  have h := entropy_injective (p.push f) e.injective
  rw [assoc] at h
  change entropy (joint p x (fun i ↦ (y i, z i))) = entropy (joint p (fun i ↦ (x i, y i)) z) at h
  rw [given_chain, given_chain p (fun i ↦ (x i, y i)) z] at h
  change entropy (joint p y z) + _ = _ at h
  rw [given_chain] at h
  linarith

theorem mutual_given (p : Distribution Ω) (x : Ω → A) (y : Ω → B) :
    mutualInfo p y x = entropy (p.push x) - given p x y := by
  let f := fun i ↦ (y i, x i)
  have e : ((p.push f).push Prod.swap) = joint p x y := Distribution.ext (p.push_comp f _)
  have h := entropy_injective (p.push f) (Equiv.prodComm B A).injective
  change entropy ((p.push f).push Prod.swap) = entropy (joint p y x) at h
  rw [e, given_chain] at h
  rw [joint_entropy, ← h]
  ring

theorem given_refinement (p : Distribution Ω) (x : Ω → A) (y : Ω → B) (t : B → C) :
    given p x y ≤ given p x (t ∘ y) := by
  have le := mutual_processing p y x t
  rw [mutual_given, mutual_given] at le
  linarith

end Musiclib.Cognition.InfoTheory
