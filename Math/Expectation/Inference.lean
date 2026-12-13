import Math.Cognition.Processing

noncomputable section
namespace Musiclib.Expectation.Inference
open Musiclib.Cognition.InfoTheory Real
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem surprise_top_iff (p : Distribution α) (x : α) :
    surprisal p x = ⊤ ↔ p.prob x = 0 := by
  by_cases h : p.prob x = 0 <;> simp [surprisal, h]

theorem kl_top_iff (p q : Distribution α) :
    kl p q = ⊤ ↔ ∃ x, 0 < p.prob x ∧ q.prob x = 0 := by
  constructor
  · intro h
    by_contra! hn
    have hd : Covers p q := fun x hx ↦ (q.nonneg x).lt_of_ne (Ne.symm (hn x hx))
    simp [kl, hd] at h
  · rintro ⟨_, hp, hq⟩
    exact (missing_support hp hq).2

theorem kl_processing_iff (p q : Distribution α) (f : α → β) :
    kl (p.push f) (q.push f) = kl p q ↔
      if Covers p q then
        ∀ x, p.prob x = q.prob x * ((p.push f).prob (f x) / (q.push f).prob (f x))
      else ∃ y, 0 < (p.push f).prob y ∧ (q.push f).prob y = 0 := by
  by_cases h : Covers p q
  · rw [if_pos h, kl_finite h, kl_finite (h.push f), WithTop.coe_eq_coe]
    exact data_processing_eq p q f h
  · rw [if_neg h, show kl p q = ⊤ by simp [kl, h]]
    exact kl_top_iff _ _

theorem joint_entropy (p : Distribution α) (f : α → β) (g : α → γ) :
    mutualInfo p f g = entropy (p.push f) + entropy (p.push g) - entropy (joint p f g) := by
  have point (x : α) :
      p.prob x * log ((independent (p.push f) (p.push g)).prob (f x, g x)) =
      p.prob x * log ((p.push f).prob (f x)) + p.prob x * log ((p.push g).prob (g x)) := by
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    change p.prob x * log ((p.push f).prob (f x) * (p.push g).prob (g x)) = _
    rw [log_mul (hx.trans_le (p.le_push f x)).ne' (hx.trans_le (p.le_push g x)).ne', mul_add]
  unfold mutualInfo divergence
  congr 1
  unfold crossFinite entropy joint
  rw [p.integrate (fun x ↦ (f x, g x))
      (fun z ↦ log ((independent (p.push f) (p.push g)).prob z)),
    p.integrate f (fun y ↦ log ((p.push f).prob y)),
    p.integrate g (fun y ↦ log ((p.push g).prob y))]
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  ring

theorem observed_information (p : Distribution α) (f : α → β) :
    mutualInfo p f id = entropy (p.push f) := by
  rw [joint_entropy, entropy_injective p Function.injective_id, joint,
    entropy_injective p (show Function.Injective (fun x ↦ (f x, id x)) from
      fun _ _ h ↦ congrArg Prod.snd h)]
  ring

theorem lossless_iff (p : Distribution α) (f : α → β) :
    conditionalEntropy p f = 0 ↔
    ∀ x y, 0 < p.prob x → 0 < p.prob y → f x = f y → x = y := by
  have chain := entropy_chain p f
  rw [show conditionalEntropy p f = 0 ↔ entropy (p.push f) = entropy p by
    constructor <;> intro h <;> linarith, entropy_projection_eq]
  constructor
  · intro e x y hx hy hxy
    by_contra ne
    have hs : p.prob x < (p.push f).prob (f x) := by
      change p.prob x < ∑ z, if f z = f x then p.prob z else 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl]
      refine lt_add_of_pos_right _ (Finset.sum_pos' ?_ ⟨y,
        Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ y⟩, ?_⟩)
      · intro z _
        split <;> simp [p.nonneg]
      · simpa [hxy] using hy
    exact hs.ne' (e x hx)
  · intro inj x hx
    change (∑ y, if f y = f x then p.prob y else 0) = p.prob x
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
    · simp
    intro y _ ne
    split
    · exact le_antisymm (not_lt.mp (fun hy ↦ ne (inj y x hy hx ‹f y = f x›))) (p.nonneg y)
    · rfl

def otherMass (p : Distribution α) (f : α → β) (x : α) :=
  ∑ y ∈ Finset.univ.erase x, if f y = f x then p.prob y else 0

theorem fibre_split (p : Distribution α) (f : α → β) (x : α) :
    (p.push f).prob (f x) = p.prob x + otherMass p f x := by
  change (∑ y, if f y = f x then p.prob y else 0) = _
  rw [otherMass, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl]

theorem mode_iff (p : Distribution α) (f : α → β) (x : α) :
    mode (p.push f) (f x) ↔
    ∀ y, otherMass p f y - otherMass p f x ≤ p.prob x - p.prob y := by
  constructor
  · intro h y
    have e := h (f y)
    rw [fibre_split, fibre_split] at e
    linarith
  intro h z
  rcases ((p.push f).nonneg z).eq_or_lt with hz | hz
  · exact hz.ge.trans ((p.push f).nonneg _)
  obtain ⟨y, rfl, _⟩ := (p.push_pos f z).mp hz
  rw [fibre_split, fibre_split]
  linarith [h y]

theorem mode_image_iff (p : Distribution α) (f : α → β) :
    (∀ z, mode (p.push f) z ↔ ∃ x, mode p x ∧ f x = z) ↔
    (∀ x, mode p x → ∀ y, otherMass p f y - otherMass p f x ≤ p.prob x - p.prob y) ∧
    (∀ z, (∀ x, mode p x → f x ≠ z) → ∃ w, (p.push f).prob z < (p.push f).prob w) := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ (mode_iff p f x).mp ((h _).mpr ⟨x, hx, rfl⟩), fun z hz ↦ ?_⟩
    by_contra! hm
    obtain ⟨x, hx, e⟩ := (h z).mp hm
    exact hz x hx e
  rintro ⟨best, strict⟩ z
  constructor
  · intro hz
    by_contra! h
    obtain ⟨w, hw⟩ := strict z h
    exact hw.not_ge (hz w)
  · rintro ⟨x, hx, rfl⟩
    exact (mode_iff p f x).mpr (best x hx)

open Listening in
theorem listening_information :
    mutualInfo readings distance id = entropy readings ∧
    mutualInfo readings (fun i ↦ (note i).1.pitchClass) id < entropy readings ∧
    mutualInfo readings (fun i ↦ decide (1 < (note i).2)) id < entropy readings := by
  simp only [observed_information]
  exact observations

end Musiclib.Expectation.Inference
