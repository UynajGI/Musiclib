import Math.Rhythm.Switching

/-! # An asymmetric complement on the cosets of the product subgroup -/

namespace Musiclib.Math.Rhythm.Vuza.Switching

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- Coordinates in an extension; `rep` is a set-theoretic section, with no additivity requirement. -/
structure Layers (G H K : Type*) [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] where
  proj : G →+ K
  embed : H →+ G
  rep : K → G
  rem : G → H
  proj_embed : ∀ x, proj (embed x) = 0
  proj_rep : ∀ q, proj (rep q) = q
  rep_zero : rep 0 = 0
  rem_rep : ∀ q, rem (rep q) = 0
  rem_add : ∀ g x, rem (g + embed x) = rem g + x
  decompose : ∀ g, rep (proj g) + embed (rem g) = g

namespace Layers
variable (D : Layers G H K)

@[simp] theorem rem_zero : D.rem 0 = 0 := D.rep_zero ▸ D.rem_rep 0
@[simp] theorem rem_embed (x : H) : D.rem (D.embed x) = x := by simpa using D.rem_add 0 x

private theorem eq_embed {g : G} (h : D.proj g = 0) : g = D.embed (D.rem g) := by
  simpa [h,D.rep_zero] using (D.decompose g).symm

private theorem rem_sub (g : G) (x : H) : D.rem (g-D.embed x) = D.rem g - x := by
  simpa [sub_eq_add_neg] using D.rem_add g (-x)

def lifted (S : Set H) : Set G := {g | D.proj g = 0 ∧ D.rem g ∈ S}

noncomputable def switched (R C : Set H) : Set G := by
  classical exact {g | if D.proj g = 0 then D.rem g ∈ R else D.rem g ∈ C}

@[simp] theorem mem_lifted_embed (S : Set H) (x : H) : D.embed x ∈ D.lifted S ↔ x ∈ S := by
  simp [lifted,D.proj_embed]

@[simp] theorem mem_switched_embed (R C : Set H) (x : H) : D.embed x ∈ D.switched R C ↔ x ∈ R := by
  classical simp [switched,D.proj_embed]

theorem switched_covers {S R C : Set H} (hr : Covers S R) (hc : Covers S C) :
    Covers (D.lifted S) (D.switched R C) := by
  classical
  intro g
  let T := if D.proj g = 0 then R else C
  have hT : Covers S T := by dsimp [T]; split <;> assumption
  have subtract (x : H) : g - D.embed x ∈ D.switched R C ↔ D.rem g - x ∈ T := by
    by_cases h : D.proj g = 0 <;> simp [switched,T,h,D.proj_embed,D.rem_sub]
  obtain ⟨s, ⟨hs, hres⟩, hu⟩ := hT (D.rem g)
  refine ⟨D.embed s, ⟨(D.mem_lifted_embed _ _).mpr hs, (subtract s).mpr hres⟩, ?_⟩
  rintro z ⟨hz,ht⟩
  have ez := D.eq_embed hz.1
  have hrem : D.rem g-D.rem z ∈ T := (subtract _).mp (ez ▸ ht)
  exact ez.trans (congrArg D.embed (hu (D.rem z) ⟨hz.2,hrem⟩))

theorem lifted_aperiodic {S : Set H} (h₀ : (0 : H) ∈ S) (hs : ∀ t, Stable S t → t = 0)
    (t : G) (h : Stable (D.lifted S) t) : t = 0 := by
  have z : 0 ∈ D.lifted S := by simpa using (D.mem_lifted_embed S 0).mpr h₀
  have ht : t ∈ D.lifted S := by simpa using (h 0).mpr z
  have et := D.eq_embed ht.1
  have small : Stable S (D.rem t) := by
    intro x
    rw [← D.mem_lifted_embed S, map_add, ← et, h, D.mem_lifted_embed]
  rw [et, hs _ small, map_zero]

/-- The exceptional row coset fixes the image of a period in `K`. The two complementary
patterns then force its remaining component to vanish. -/
theorem switched_aperiodic [Nontrivial K] {R C : Set H}
    (distinct : ∀ u, ¬ ∀ x ∈ R, x+u ∈ C)
    (joint : ∀ u, Stable R u → Stable C u → u = 0) (t : G)
    (h : Stable (D.switched R C) t) : t = 0 := by
  classical
  have ht : D.proj t = 0 := by
    by_contra hn
    apply distinct (D.rem t)
    intro x hx
    have hm := (h (D.embed x)).mpr ((D.mem_switched_embed _ _ _).mpr hx)
    simpa [switched,D.proj_embed,hn,add_comm (D.embed x),D.rem_add,add_comm] using hm
  have et := D.eq_embed ht
  have shr : Stable R (D.rem t) := by
    intro x
    rw [← D.mem_switched_embed R C, map_add, ← et, h, D.mem_switched_embed]
  obtain ⟨q,hq⟩ := exists_ne (0 : K)
  have fill (x : H) : D.rep q + D.embed x ∈ D.switched R C ↔ x ∈ C := by
    simp [switched,D.proj_rep,D.proj_embed,D.rem_add,D.rem_rep,hq]
  have shc : Stable C (D.rem t) := by
    intro x
    rw [← fill, map_add, ← add_assoc, ← et, h, fill]
  rw [et,joint _ shr shc,map_zero]

end Layers
end Musiclib.Math.Rhythm.Vuza.Switching
