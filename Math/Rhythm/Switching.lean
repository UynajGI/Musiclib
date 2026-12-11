import Math.Rhythm.CompositeBlocks

/-! # Row and column complements for the de Bruijn construction -/

namespace Musiclib.Math.Rhythm.Vuza.Switching

variable {X Y Q U : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q] [AddCommGroup U]

/-- The value of a period is unchanged by translating the argument of the membership predicate. -/
def Stable {G : Type*} [Add G] (S : Set G) (v : G) := ∀ x, x+v ∈ S ↔ x ∈ S

def Covers {G : Type*} [Sub G] (S R : Set G) := ∀ z, ∃! a, a ∈ S ∧ z-a ∈ R

/-- One axis, with an aperiodic system of representatives for the fibers of `proj`. -/
structure Axis (X Q : Type*) [AddCommGroup X] [AddCommGroup Q] where
  proj : X →+ Q
  rep : Q → X
  proj_rep : ∀ q, proj (rep q) = q
  rep_zero : rep 0 = 0
  marker : Q
  marker_ne : marker ≠ 0
  extra : X
  extra_ne : extra ≠ 0
  proj_extra : proj extra = 0
  aperiodic : ∀ t, Stable {x | x = rep (proj x)} t → t = 0

variable (A : Axis X Q) (B : Axis Y U)

def rect : Set (X × Y) := {s | s.1 = A.rep (A.proj s.1) ∧ s.2 = B.rep (B.proj s.2)}

private noncomputable def mark (q : Q) (y : Y) : Q := by classical exact if y = 0 then q else 0

noncomputable def row : Set (X × Y) := {z | B.proj z.2 = 0 ∧ A.proj z.1 = mark A.marker z.2}
noncomputable def col : Set (X × Y) := {z | (z.2,z.1) ∈ row B A}

theorem rect_zero : (0 : X × Y) ∈ rect A B := by simp [rect, A.rep_zero, B.rep_zero]

theorem rect_aperiodic (t : X × Y) (h : Stable (rect A B) t) : t = 0 := by
  have hz := (h 0).mpr (rect_zero A B)
  have ht : t ∈ rect A B := by simpa using hz
  apply Prod.ext
  · apply A.aperiodic
    intro x
    have e := h (x, 0)
    constructor
    · intro hx
      exact ((e.mp ⟨hx, by simpa using ht.2⟩).1)
    · intro hx
      exact (e.mpr ⟨hx, by simp [B.rep_zero]⟩).1
  · apply B.aperiodic
    intro y
    have e := h (0, y)
    constructor
    · intro hy
      exact (e.mp ⟨by simpa using ht.1, hy⟩).2
    · intro hy
      exact (e.mpr ⟨by simp [A.rep_zero], hy⟩).2

theorem row_covers : Covers (rect A B) (row A B) := by
  rintro ⟨x,y⟩
  let sy := B.rep (B.proj y)
  let m := mark A.marker (y-sy)
  let sx := A.rep (A.proj x-m)
  refine ⟨(sx,sy), ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩, ?_⟩
  · simp [sx,A.proj_rep]
  · simp [sy,B.proj_rep]
  · change B.proj (y-sy) = 0
    simp [sy,B.proj_rep]
  · change A.proj (x-sx) = m
    simp [sx,A.proj_rep]
  · rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hy,hx⟩
    change B.proj (y-v) = 0 at hy
    change A.proj (x-u) = mark A.marker (y-v) at hx
    rw [map_sub, sub_eq_zero] at hy
    have ev : v = sy := hv.trans (congrArg B.rep hy.symm)
    subst v
    change A.proj (x-u) = m at hx
    rw [map_sub] at hx
    exact Prod.ext (hu.trans (congrArg A.rep (by rw [← hx]; simp))) rfl

theorem col_covers : Covers (rect A B) (col A B) := by
  rintro ⟨x,y⟩
  obtain ⟨⟨sy,sx⟩,⟨⟨hy,hx⟩,hr⟩,uniq⟩ := row_covers B A (y,x)
  refine ⟨(sx,sy),⟨⟨hx,hy⟩,hr⟩,?_⟩
  rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,hc⟩
  have eq := uniq (v,u) ⟨⟨hv,hu⟩,hc⟩
  exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)

private theorem marked_row : (A.rep A.marker, (0 : Y)) ∈ row A B := by
  simp [row,mark,A.proj_rep]

/-- One complement has two different first-coordinate residues; the other has only zero. -/
theorem row_not_translate_col (t : X × Y) : ¬ ∀ z ∈ row A B, z+t ∈ col A B := by
  intro h
  have h₁ := (h _ (marked_row A B)).1
  have mem : ((0 : X), B.extra) ∈ row A B := by simp [row,mark,B.extra_ne,B.proj_extra]
  have h₂ := (h _ mem).1
  change A.proj (A.rep A.marker + t.1) = 0 at h₁
  change A.proj (0 + t.1) = 0 at h₂
  simp only [zero_add] at h₂
  simpa [A.proj_rep,h₂,A.marker_ne] using h₁

/-- Switching between the two complements removes every common nonzero translation. -/
theorem joint_aperiodic (t : X × Y) (hr : Stable (row A B) t) (hc : Stable (col A B) t) : t = 0 := by
  have first := (hr (A.rep A.marker,0)).mpr (marked_row A B)
  have second := (hc (0,B.rep B.marker)).mpr (marked_row B A)
  obtain ⟨hy,hx⟩ := first
  obtain ⟨hu,hv⟩ := second
  change B.proj (0+t.2) = 0 at hy
  change A.proj (0+t.1) = 0 at hu
  simp only [zero_add] at hy hu
  change A.proj (A.rep A.marker+t.1) = mark A.marker (0+t.2) at hx
  change B.proj (B.rep B.marker+t.2) = mark B.marker (0+t.1) at hv
  apply Prod.ext
  · by_contra hn
    simpa [mark,B.proj_rep,hy,show t.1 ≠ 0 from hn,B.marker_ne] using hv
  · by_contra hn
    simpa [mark,A.proj_rep,hu,show t.2 ≠ 0 from hn,A.marker_ne] using hx

end Musiclib.Math.Rhythm.Vuza.Switching
