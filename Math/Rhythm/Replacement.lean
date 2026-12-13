import Math.SetTheory.Fourier

namespace Musiclib.Math.Rhythm.Vuza
open Musiclib.Math.SetTheory Finset Function ZMod

variable {n : ℕ}

section Replacement
variable [NeZero n]

theorem remove_common (A D B : Finset (ZMod n)) (t : ZMod n) :
    convolution D B t = convolution A B t ↔ convolution (D \ A) B t = convolution (A \ D) B t := by
  let F (S : Finset (ZMod n)) := univ.filter fun x ↦ x ∈ S ∧ t - x ∈ B
  have diff (S T : Finset (ZMod n)) : F (S \ T) = F S \ F T := by
    ext x
    simp only [F, mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  change (F D).card = (F A).card ↔ (F (D \ A)).card = (F (A \ D)).card
  rw [diff, diff, card_sdiff_eq_card_sdiff_iff]

theorem replacement_iff {A B : Finset (ZMod n)} (h : Tiling A B) (D : Finset (ZMod n)) :
    Tiling D B ↔ ∀ t, convolution (D \ A) B t = convolution (A \ D) B t := by
  rw [tiling_iff_convolution]
  exact forall_congr' fun t ↦ by rw [← remove_common, (tiling_iff_convolution A B).mp h t]

theorem replacement_spectrum {A B : Finset (ZMod n)} (h : Tiling A B) (D : Finset (ZMod n)) :
    Tiling D B ↔ ∀ k, dft (pulse B) k ≠ 0 → dft (pulse D) k = dft (pulse A) k := by
  rw [replacement_iff h]
  simp_rw [← remove_common]
  constructor
  · intro eq k ne
    have e := dft_convolution D B k
    rw [funext eq, dft_convolution] at e
    exact mul_right_cancel₀ ne e.symm
  · intro eq t
    have e : (fun x ↦ (convolution D B x : ℂ)) = fun x ↦ (convolution A B x : ℂ) := by
      apply dft.injective
      funext k
      rw [dft_convolution, dft_convolution]
      by_cases hz : dft (pulse B) k = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [eq k hz]
    exact_mod_cast congrFun e t

end Replacement

def sumset (A B : Finset (ZMod n)) := (A ×ˢ B).image fun p ↦ p.1 + p.2

def NoOverlap (A B : Finset (ZMod n)) := Injective (fun p : A × B ↦ p.1.val + p.2.val)

def tripleSum (A B C : Finset (ZMod n)) (p : (A × B) × C) := p.1.1.val + p.1.2.val + p.2.val

theorem composite_iff (A B C : Finset (ZMod n)) :
    Bijective (tripleSum A B C) ↔ NoOverlap A B ∧ Tiling (sumset A B) C := by
  let pack (p : A × B) : sumset A B := ⟨p.1.val + p.2.val,
    mem_image.mpr ⟨(p.1.val, p.2.val), mem_product.mpr ⟨p.1.property, p.2.property⟩, rfl⟩⟩
  let f (p : (A × B) × C) := (pack p.1, p.2)
  let g (p : (sumset A B) × C) := p.1.val + p.2.val
  have onto : Surjective f := by
    rintro ⟨⟨x, hx⟩, c⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact ⟨((⟨a, ha⟩, ⟨b, hb⟩), c), rfl⟩
  change Bijective (g ∘ f) ↔ NoOverlap A B ∧ Bijective g
  constructor
  · intro h
    obtain ⟨p, _⟩ := h.2 0
    refine ⟨?_, ?_, ?_⟩
    · intro u v e
      have eq : g (f (u, p.2)) = g (f (v, p.2)) := congrArg (· + p.2.val) e
      exact congrArg Prod.fst (h.1 eq)
    · intro u v e
      obtain ⟨x, rfl⟩ := onto u
      obtain ⟨y, rfl⟩ := onto v
      exact congrArg f (h.1 e)
    · intro t
      obtain ⟨q, hq⟩ := h.2 t
      exact ⟨f q, hq⟩
  · rintro ⟨inj, h⟩
    refine h.comp ⟨?_, onto⟩
    intro p q e
    have snd := congrArg (fun v : (sumset A B) × C ↦ v.2) e
    exact Prod.ext (inj (congrArg (fun v : (sumset A B) × C ↦ v.1.val) e)) snd

theorem replacement_period :
    let A : Finset (ZMod 6) := {0, 1, 2}
    let D : Finset (ZMod 6) := {0, 2, 4}
    let B : Finset (ZMod 6) := {0, 3}
    Tiling A B ∧ Tiling D B ∧ Aperiodic A ∧ (2 : ZMod 6) ∈ periods D := by
  dsimp only
  simp only [tiling_iff_convolution]
  unfold Aperiodic
  change _ ∧ _ ∧ (∀ t : ZMod 6, (∀ x, x+t ∈ ({0, 1, 2} : Finset (ZMod 6)) ↔
    x ∈ ({0, 1, 2} : Finset (ZMod 6))) → t = 0) ∧
    (∀ x : ZMod 6, x+2 ∈ ({0, 2, 4} : Finset (ZMod 6)) ↔ x ∈ ({0, 2, 4} : Finset (ZMod 6)))
  decide +kernel

theorem pairwise_not_enough :
    let A : Finset (ZMod 8) := {0, 1}
    let B : Finset (ZMod 8) := {0, 2}
    let C : Finset (ZMod 8) := {0, 3}
    A.card * B.card * C.card = 8 ∧ NoOverlap A B ∧ NoOverlap B C ∧ NoOverlap A C ∧
      ¬ Bijective (tripleSum A B C) ∧ convolution (sumset A B) C 3 = 2 ∧
      convolution (sumset A B) C 7 = 0 := by
  dsimp only
  rw [composite_iff, tiling_iff_convolution]
  unfold NoOverlap
  decide +kernel

end Musiclib.Math.Rhythm.Vuza
