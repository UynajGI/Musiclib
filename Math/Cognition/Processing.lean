import Math.Cognition.Projection

noncomputable section
namespace Musiclib.Cognition.InfoTheory
open Real
open scoped Classical

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Distribution.ext {p q : Distribution α} (h : p.prob = q.prob) : p = q := by
  cases p
  cases q
  cases h
  rfl

def divergence (p q : Distribution α) := crossFinite p q - entropy p

theorem kl_finite {p q : Distribution α} (h : Covers p q) :
    kl p q = ↑(divergence p q) := by simp [kl, h, divergence]

def restore (p q : Distribution α) (f : α → β) (h : Covers p q) : Distribution α where
  prob x := q.prob x * ((p.push f).prob (f x) / (q.push f).prob (f x))
  nonneg x := mul_nonneg (q.nonneg x) (div_nonneg ((p.push f).nonneg _) ((q.push f).nonneg _))
  total := by
    rw [← q.integrate f (fun y ↦ (p.push f).prob y / (q.push f).prob y), ← (p.push f).total]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases ((p.push f).nonneg y).eq_or_lt with hy | hy
    · simp [← hy]
    exact mul_div_cancel₀ _ ((h.push f y hy).ne')

theorem restore_covers (p q : Distribution α) (f : α → β) (h : Covers p q) :
    Covers p (restore p q f h) := by
  intro x hx
  exact mul_pos (h x hx)
    (div_pos (hx.trans_le (p.le_push f x)) ((h x hx).trans_le (q.le_push f x)))

theorem divergence_chain (p q : Distribution α) (f : α → β) (h : Covers p q) :
    divergence p q = divergence (p.push f) (q.push f) + divergence p (restore p q f h) := by
  have point (x : α) : p.prob x * log ((restore p q f h).prob x) =
      p.prob x * log (q.prob x) + p.prob x * log ((p.push f).prob (f x)) -
      p.prob x * log ((q.push f).prob (f x)) := by
    rcases (p.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    have a := (hx.trans_le (p.le_push f x)).ne'
    have b := ((h x hx).trans_le (q.le_push f x)).ne'
    simp only [restore, log_mul (h x hx).ne' (div_ne_zero a b), log_div a b]
    ring
  unfold divergence crossFinite entropy
  rw [p.integrate f (fun y ↦ log ((p.push f).prob y)),
    p.integrate f (fun y ↦ log ((q.push f).prob y))]
  simp_rw [point]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem data_processing (p q : Distribution α) (f : α → β) (h : Covers p q) :
    divergence (p.push f) (q.push f) ≤ divergence p q := by
  rw [divergence_chain p q f h]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (cross_lower _ _ (restore_covers p q f h)))

theorem data_processing_eq (p q : Distribution α) (f : α → β) (h : Covers p q) :
    divergence (p.push f) (q.push f) = divergence p q ↔
    ∀ x, p.prob x = q.prob x * ((p.push f).prob (f x) / (q.push f).prob (f x)) := by
  rw [divergence_chain p q f h]
  constructor
  · intro eq x
    by_contra ne
    have pos : 0 < divergence p (restore p q f h) :=
      sub_pos.mpr (cross_strict _ _ (restore_covers p q f h) x ne)
    exact (lt_add_of_pos_right _ pos).ne eq
  · intro eq
    have e : p = restore p q f h := Distribution.ext (funext eq)
    rw [← e]
    simp [divergence, crossFinite, entropy]

theorem kl_processing (p q : Distribution α) (f : α → β) :
    kl (p.push f) (q.push f) ≤ kl p q := by
  by_cases h : Covers p q
  · rw [kl_finite h, kl_finite (h.push f)]
    exact WithTop.coe_le_coe.mpr (data_processing _ _ _ h)
  · simp [kl, h]

def independent (p : Distribution α) (q : Distribution β) : Distribution (α × β) where
  prob x := p.prob x.1 * q.prob x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, p.total, q.total]

def joint (p : Distribution α) (f : α → β) (g : α → γ) := p.push (fun x ↦ (f x, g x))

theorem joint_covers (p : Distribution α) (f : α → β) (g : α → γ) :
    Covers (joint p f g) (independent (p.push f) (p.push g)) := by
  intro y hy
  obtain ⟨x, rfl, hx⟩ := (p.push_pos (fun x ↦ (f x, g x)) y).mp hy
  exact mul_pos (hx.trans_le (p.le_push f x)) (hx.trans_le (p.le_push g x))

def mutualInfo (p : Distribution α) (f : α → β) (g : α → γ) :=
  divergence (joint p f g) (independent (p.push f) (p.push g))

theorem mutual_nonneg (p : Distribution α) (f : α → β) (g : α → γ) : 0 ≤ mutualInfo p f g :=
  sub_nonneg.mpr (cross_lower _ _ (joint_covers p f g))

theorem mutualInfo_eq_zero_iff (p : Distribution α) (f : α → β) (g : α → γ) :
    mutualInfo p f g = 0 ↔ joint p f g = independent (p.push f) (p.push g) := by
  rw [mutualInfo, divergence]
  constructor
  · intro h
    apply Distribution.ext
    funext y
    by_contra ne
    have hcover := joint_covers p f g
    have strict := cross_strict (joint p f g) (independent (p.push f) (p.push g))
      hcover y ne
    exact strict.ne (sub_eq_zero.mp h).symm
  · intro h
    rw [h]
    exact sub_self _

theorem independent_map (p : Distribution β) (q : Distribution γ) (t : β → δ) :
    (independent p q).push (fun y ↦ (t y.1, y.2)) = independent (p.push t) q := by
  apply Distribution.ext
  funext y
  obtain ⟨u, v⟩ := y
  simp only [Distribution.push, independent, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : t i = u <;> simp [hi]

theorem mutual_processing (p : Distribution α) (f : α → β) (g : α → γ) (t : β → δ) :
    mutualInfo p (t ∘ f) g ≤ mutualInfo p f g := by
  have h := data_processing _ _ (fun y : β × γ ↦ (t y.1, y.2)) (joint_covers p f g)
  rw [independent_map, Distribution.ext (p.push_comp f t)] at h
  unfold joint at h
  rw [Distribution.ext (p.push_comp _ _)] at h
  exact h

theorem mutual_processing_eq (p : Distribution α) (f : α → β) (g : α → γ) (t : β → δ) :
    mutualInfo p (t ∘ f) g = mutualInfo p f g ↔
    ∀ y : β × γ, (joint p f g).prob y = (independent (p.push f) (p.push g)).prob y *
      ((joint p (t ∘ f) g).prob (t y.1, y.2) /
        (independent (p.push (t ∘ f)) (p.push g)).prob (t y.1, y.2)) := by
  have h := data_processing_eq _ _ (fun y : β × γ ↦ (t y.1, y.2)) (joint_covers p f g)
  rw [independent_map, Distribution.ext (p.push_comp f t)] at h
  unfold joint at h
  rw [Distribution.ext (p.push_comp _ _)] at h
  exact h

open Listening in
theorem Listening.interval_information (g : Fin 3 → γ) :
    mutualInfo readings distance g = mutualInfo readings id g := by
  have inj : Function.Injective distance := by intro i j; revert i j; decide +kernel
  have e : Function.invFun distance ∘ distance = id := funext (Function.leftInverse_invFun inj)
  refine le_antisymm (mutual_processing readings id g distance) ?_
  have h := mutual_processing readings distance g (Function.invFun distance)
  rwa [e] at h

end Musiclib.Cognition.InfoTheory
