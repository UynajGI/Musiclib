import Math.Rhythm.PrimeFactor

/-! # Restricting cyclic tilings to quotient fibres -/

namespace Musiclib.Math.Rhythm.Vuza
open Switching Finset

namespace Fibre
variable {m k : ℕ} [NeZero m] [NeZero k]
local notation "D" => cyclicLayers m k

def point (q : ZMod k) (x : ZMod m) : ZMod (m*k) := (D).rep q + (D).embed x

@[simp] theorem proj_point (q : ZMod k) (x : ZMod m) : (D).proj (point q x) = q := by
  simp [point,(D).proj_rep,(D).proj_embed]
@[simp] theorem rem_point (q : ZMod k) (x : ZMod m) : (D).rem (point q x) = x := by
  simp [point,(D).rem_add,(D).rem_rep]
@[simp] theorem point_coords (g : ZMod (m*k)) : point ((D).proj g) ((D).rem g) = g := (D).decompose g

def slice (S : Finset (ZMod (m*k))) (q : ZMod k) : Finset (ZMod m) :=
  univ.filter fun x => point q x ∈ S

@[simp] theorem mem_slice {S : Finset (ZMod (m*k))} {q : ZMod k} {x : ZMod m} :
    x ∈ slice S q ↔ point q x ∈ S := by simp [slice]

theorem card_single {A : Finset (ZMod (m*k))} {c : ZMod k} (hc : ∀ a ∈ A, (D).proj a = c) :
    (slice A c).card = A.card := by
  have im : (slice A c).image (point c) = A := by
    ext x
    constructor
    · intro h; obtain ⟨y,hy,rfl⟩ := mem_image.mp h; exact mem_slice.mp hy
    · intro h
      have e : point c ((D).rem x) = x := hc x h ▸ point_coords x
      exact mem_image.mpr ⟨(D).rem x,mem_slice.mpr (by rwa [e]),e⟩
  have inj : Function.Injective (point (m := m) c) := fun x y h => by simpa using congrArg (D).rem h
  exact (card_image_of_injective _ inj).symm.trans (congrArg Finset.card im)

/-- Inside each fibre of the second factor, removing the two coset representatives leaves
an exact tiling of the subgroup by one fixed first factor. -/
theorem tiling {A B : Finset (ZMod (m*k))} (h : Tiling A B) {c : ZMod k}
    (hc : ∀ a ∈ A, (D).proj a = c) (q : ZMod k) : Tiling (slice A c) (slice B q) := by
  let src (v : slice A c × slice B q) : A × B :=
    (⟨point c v.1.val,mem_slice.mp v.1.property⟩,⟨point q v.2.val,mem_slice.mp v.2.property⟩)
  have add (x y : ZMod m) : point c x + point q y = (D).rep c + (D).rep q + (D).embed (x+y) := by
    simp only [point,map_add]; abel
  constructor
  · intro v w e
    have he : (src v).1.val + (src v).2.val = (src w).1.val + (src w).2.val := by
      change point c _ + point q _ = point c _ + point q _
      rw [add,add,show v.1.val+v.2.val=w.1.val+w.2.val from e]
    have eq := h.injective he
    apply Prod.ext <;> apply Subtype.ext
    · simpa [src] using congrArg (fun z : A × B => (D).rem z.1.val) eq
    · simpa [src] using congrArg (fun z : A × B => (D).rem z.2.val) eq
  · intro z
    obtain ⟨⟨a,b⟩,he⟩ := h.surjective ((D).rep c + (D).rep q + (D).embed z)
    change a.val+b.val = _ at he
    have ha := hc a.val a.property
    have hb : (D).proj b.val = q := by
      have pe := congrArg (D).proj he
      simpa [ha,(D).proj_rep,(D).proj_embed] using pe
    have ea : point c ((D).rem a.val) = a.val := ha ▸ point_coords a.val
    have eb : point q ((D).rem b.val) = b.val := hb ▸ point_coords b.val
    refine ⟨(⟨(D).rem a.val,mem_slice.mpr (by rw [ea]; exact a.property)⟩,⟨(D).rem b.val,mem_slice.mpr (by rw [eb]; exact b.property)⟩),?_⟩
    have ee : (D).embed ((D).rem a.val+(D).rem b.val) = (D).embed z := by
      apply add_left_cancel (a := (D).rep c+(D).rep q)
      rw [← add,ea,eb,he]
    simpa only [Layers.rem_embed] using congrArg (D).rem ee

/-- A period shared by the nonempty fibres lifts to a period of the original factor. -/
theorem period_of_slices {S : Finset (ZMod (m*k))} {t : ZMod m}
    (h : ∀ q, t ∈ periods (slice S q)) : (D).embed t ∈ periods S := by
  intro g
  have e : point ((D).proj g) ((D).rem g+t) = g+(D).embed t := by simp only [point,map_add,← add_assoc,(D).decompose]
  simpa only [mem_slice,e,point_coords] using h ((D).proj g) ((D).rem g)

theorem period_of_single {A : Finset (ZMod (m*k))} {c : ZMod k} (hc : ∀ a ∈ A, (D).proj a = c)
    {t : ZMod m} (h : t ∈ periods (slice A c)) : (D).embed t ∈ periods A := by
  apply period_of_closed
  intro x hx
  have he : point c ((D).rem x) = x := hc x hx ▸ point_coords x
  have hm := (h ((D).rem x)).mpr (mem_slice.mpr (by rwa [he]))
  simpa only [mem_slice,point,map_add,← add_assoc,show (D).rep c+(D).embed ((D).rem x)=x from he] using hm

theorem aperiodic_single {A : Finset (ZMod (m*k))} {c : ZMod k}
    (hc : ∀ a ∈ A, (D).proj a = c) (ha : Aperiodic A) : Aperiodic (slice A c) := by
  intro t ht
  simpa using congrArg (D).rem (ha _ (period_of_single hc ht))

theorem card_slice {A B : Finset (ZMod (m*k))} (h : Tiling A B) {c : ZMod k}
    (hc : ∀ a ∈ A, (D).proj a = c) (q : ZMod k) : (slice B q).card*k = B.card := by
  have eq := card_mul (tiling h hc q)
  rw [card_single hc] at eq
  have ha : 0 < A.card := Nat.pos_of_mul_pos_right (eq ▸ NeZero.pos m)
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [← Nat.mul_assoc,eq,card_mul h]

theorem constant_residue {A : Finset (ZMod (m*k))} (hn : A.Nonempty)
    (hs : OneResidue A k (dvd_mul_left k m)) : ∃ c, ∀ a ∈ A, (D).proj a = c := by
  obtain ⟨a,ha⟩ := hn
  exact ⟨(D).proj a,fun b hb => hs ⟨b,hb⟩ ⟨a,ha⟩⟩

end Fibre
end Musiclib.Math.Rhythm.Vuza
