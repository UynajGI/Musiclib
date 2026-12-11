import Math.Geometry.Stabilizer
import Mathlib.GroupTheory.GroupAction.Basic

/-! # An open orbifold atlas for unordered pitch-class configurations

The covering coordinates are `Fin n → ℝ`, with their product topology. A chart is an
open sup-norm ball whose translates can meet it only through the center stabilizer.
Coordinate changes are restrictions of affine permutations with integer octave shifts.
-/

namespace Musiclib.Math.Geometry.VoiceLeading.Atlas
open Topology
open scoped ENNReal
noncomputable section

abbrev Coordinates (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- A voice permutation followed by one integer octave shift per output coordinate. -/
def affine (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ) : Equiv.Perm (Coordinates n) where
  toFun x i := x (e i) + 12 * (k i : ℝ)
  invFun y j := y (e.symm j) - 12 * (k (e.symm j) : ℝ)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

/-- The effective affine group, realized as permutations of the covering space. -/
def deck (n : ℕ) : Subgroup (Equiv.Perm (Coordinates n)) where
  carrier := {g | ∃ e k, g = affine e k}
  one_mem' := by refine ⟨Equiv.refl _, 0, ?_⟩; ext x i; simp [affine]
  mul_mem' := by
    rintro _ _ ⟨e,k,rfl⟩ ⟨f,l,rfl⟩
    refine ⟨e.trans f, fun i ↦ l (e i) + k i, ?_⟩
    ext x i; simp [affine, Equiv.Perm.mul_apply]; ring
  inv_mem' := by
    rintro _ ⟨e,k,rfl⟩; refine ⟨e.symm, fun i ↦ -k (e.symm i), ?_⟩
    ext x i; simp [affine, sub_eq_add_neg]

abbrev Deck (n : ℕ) := ↥(deck n)

theorem deck_formula (g : Deck n) : ∃ (e : Equiv.Perm (Fin n)) (k : Fin n → ℤ),
    ∀ (x : Coordinates n) i, (g • x) i = x (e i) + 12 * (k i : ℝ) := by
  obtain ⟨e,k,h⟩ := g.property
  exact ⟨e,k,fun x i ↦ congrArg (fun a : Equiv.Perm (Coordinates n) ↦ a x i) h⟩

theorem deck_dist (g : Deck n) (x y : Coordinates n) : dist (g • x) (g • y) = dist x y := by
  obtain ⟨e,k,h⟩ := deck_formula g
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i; rw [h,h,dist_add_right]; exact dist_le_pi_dist _ _ _
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro i; have hi := dist_le_pi_dist (g • x) (g • y) (e.symm i)
    simpa only [h, dist_add_right, Equiv.apply_symm_apply] using hi

private theorem deck_continuous (g : Deck n) : Continuous (fun x : Coordinates n ↦ g • x) :=
  (isometry_iff_dist_eq.mpr (deck_dist g)).continuous

abbrev isotropy (x : Coordinates n) := MulAction.stabilizer (Deck n) x

/-- Stabilizers at different lifts are conjugate by the actual change of coordinates. -/
theorem isotropy_conjugate (g : Deck n) (x : Coordinates n) :
    isotropy (g • x) = (isotropy x).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g x

/-- In a unit neighborhood of a lift, each voice permutation allows at most one octave vector. -/
private theorem finite_near (x : Coordinates n) : Finite {g : Deck n // dist (g • x) x < 1} := by
  classical
  choose e k h using (fun g : Deck n ↦ deck_formula g)
  apply Finite.of_injective (fun g : {g : Deck n // dist (g • x) x < 1} ↦ e g.val)
  intro a b hab
  change e a.val = e b.val at hab
  have eqk (i : Fin n) : k a.val i = k b.val i := by
    have ha := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)).mp a.property i
    have hb := (dist_pi_lt_iff (by norm_num : (0:ℝ) < 1)).mp b.property i
    rw [h,hab,Real.dist_eq,abs_lt] at ha
    rw [h,Real.dist_eq,abs_lt] at hb
    have lo : (-1:ℤ) < k a.val i - k b.val i := by
      exact_mod_cast (show (-1:ℝ) < (k a.val i : ℝ) - k b.val i by linarith)
    have hi : k a.val i - k b.val i < (1:ℤ) := by
      exact_mod_cast (show (k a.val i : ℝ) - k b.val i < 1 by linarith)
    omega
  apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro y; funext i
  change (a.val • y) i = (b.val • y) i
  rw [h,h,hab,eqk]

instance (x : Coordinates n) : Finite (isotropy x) := by
  let N := {g : Deck n // dist (g • x) x < 1}
  let : Finite N := finite_near x
  let incl (g : isotropy x) : N := ⟨g.val, by
    rw [show g.val • x = x from g.property, dist_self]; norm_num⟩
  exact Finite.of_injective incl (fun _ _ h ↦ Subtype.ext (congrArg (fun z : N ↦ z.val) h))

/-- Positive distance separates a lift from all the other points in its affine orbit. -/
private theorem separation (x : Coordinates n) : ∃ r > (0:ℝ), ∀ g : Deck n,
    dist (g • x) x < 2*r → g • x = x := by
  classical
  let N := {g : Deck n // dist (g • x) x < 1}
  let : Finite N := finite_near x
  let : Fintype N := Fintype.ofFinite _
  let moved := Finset.univ.filter (fun a : N ↦ a.val • x ≠ x)
  by_cases hn : moved.Nonempty
  · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image moved (fun b ↦ dist (b.val • x) x) hn
    have hd := dist_pos.mpr (Finset.mem_filter.mp ha).2
    refine ⟨dist (a.val • x) x/2, by positivity, ?_⟩
    intro g hg; by_contra h
    have lim : dist (g • x) x < 1 := by linarith [a.property]
    have hmin' := hmin ⟨g,lim⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change dist (a.val • x) x ≤ dist (g • x) x at hmin'; linarith
  · refine ⟨1/2, by norm_num, ?_⟩
    intro g hg; by_contra h
    exact hn ⟨⟨g,by linarith⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- Projection to the existing topological chord space. -/
def project (p : ℝ≥0∞) (x : Coordinates n) : Chord n p := chord (pitchClasses p x)

private theorem octave_iff (a b : ℝ) : (a : AddCircle (12:ℝ)) = b ↔
    ∃ k : ℤ, a = b + 12 * k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor <;> rintro ⟨k,h⟩ <;> refine ⟨k,?_⟩
  · rw [zsmul_eq_mul] at h; linarith
  · rw [zsmul_eq_mul]; linarith

/-- A pitch-class stabilizer permutation lifts uniquely to one fixing any specified
real representative. Equal pitch classes may have different real representatives. -/
theorem stabilizer_lift (p : ℝ≥0∞) (x : Coordinates n) (e : Equiv.Perm (Fin n)) :
    e ∈ stabilizer (pitchClasses p x) ↔ ∃! k : Fin n → ℤ, affine e k x = x := by
  constructor
  · intro he
    choose k hk using fun i ↦ (octave_iff _ _).mp (show (x i : AddCircle (12:ℝ)) = ↑(x (e i))
      from (he i).symm)
    refine ⟨k,funext fun i ↦ (hk i).symm,?_⟩
    intro l hl; funext i
    have hi : x (e i) + 12 * (l i : ℝ) = x i := congrFun hl i
    exact_mod_cast (show (l i : ℝ) = k i by linarith [hk i])
  · rintro ⟨k,hk,_⟩ i
    exact ((octave_iff _ _).mpr ⟨k i,(congrFun hk i).symm⟩).symm

/-- The fibers of the chord projection are exactly the affine orbits. -/
theorem project_eq_iff (p : ℝ≥0∞) (x y : Coordinates n) :
    project p x = project p y ↔ ∃ g : Deck n, g • x = y := by
  constructor
  · intro h; obtain ⟨e,he⟩ := Quotient.exact h
    have hc (i : Fin n) : (y i : AddCircle (12:ℝ)) = ↑(x (e i)) :=
      congrArg (fun v : Voicing n p ↦ v i) he
    choose k hk using fun i ↦ (octave_iff _ _).mp (hc i)
    exact ⟨⟨affine e k, e, k, rfl⟩, funext fun i ↦ (hk i).symm⟩
  · rintro ⟨g,rfl⟩; obtain ⟨e,k,h⟩ := deck_formula g
    apply Quotient.sound; refine ⟨e,?_⟩
    apply congrArg (WithLp.toLp p); funext i
    exact (octave_iff _ _).mpr ⟨k i,h x i⟩

theorem project_invariant (p : ℝ≥0∞) (g : Deck n) (x : Coordinates n) :
    project p (g • x) = project p x := ((project_eq_iff p _ _).mpr ⟨g,rfl⟩).symm

private theorem project_quotient (n : ℕ) (p : ℝ≥0∞) : IsQuotientMap (@project n p) := by
  have h : IsOpenQuotientMap (Pi.map (fun _ : Fin n ↦ ((↑) : ℝ → AddCircle (12:ℝ)))) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  have ht := (PiLp.homeomorph p (fun _ : Fin n ↦ AddCircle (12:ℝ))).symm.isQuotientMap
  exact (isQuotientMap_quotient_mk' (s := equivalence n p)).comp (ht.comp h.isQuotientMap)

theorem project_open (p : ℝ≥0∞) : IsOpenMap (@project n p) := by
  intro U hU
  apply (project_quotient n p).isOpen_preimage.mp
  have sat : project p ⁻¹' (project p '' U) = ⋃ g : Deck n, (fun z ↦ g • z) ⁻¹' U := by
    ext x; constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨g,hg⟩ := (project_eq_iff p _ _).mp he.symm
      exact Set.mem_iUnion.mpr ⟨g, show g • x ∈ U from hg.symm ▸ hy⟩
    · intro hx; obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hx
      exact ⟨g • x,hg,project_invariant p g x⟩
  rw [sat]; exact isOpen_iUnion fun g ↦ hU.preimage (deck_continuous g)

/-- Orbit slices are ordinary open cubes in real coordinates. The last field rules out
any translation or permutation outside the stabilizer on the entire cube. -/
structure Chart (n : ℕ) where
  center : Coordinates n
  radius : ℝ
  positive : 0 < radius
  slice : ∀ (g : Deck n) (x : Coordinates n), x ∈ Metric.ball center radius →
    g • x ∈ Metric.ball center radius → g ∈ isotropy center

namespace Chart

def domain (C : Chart n) := Metric.ball C.center C.radius

def target (C : Chart n) (p : ℝ≥0∞) := project p '' C.domain

theorem domain_open (C : Chart n) : IsOpen C.domain := Metric.isOpen_ball

theorem center_mem (C : Chart n) : C.center ∈ C.domain := Metric.mem_ball_self C.positive

theorem target_open (C : Chart n) (p : ℝ≥0∞) : IsOpen (C.target p) :=
  project_open p _ C.domain_open

/-- Every lift has arbitrarily small charts in any prescribed open neighborhood. -/
theorem exists_inside (x : Coordinates n) {U : Set (Coordinates n)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ C : Chart n, C.center = x ∧ C.domain ⊆ U := by
  obtain ⟨r,hr,hsep⟩ := separation x
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp hU _ hx
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  refine ⟨⟨x,t,ht,?_⟩,rfl, fun _ hy ↦ hsub (Metric.ball_subset_ball (min_le_right _ _) hy)⟩
  intro g y hy hgy; apply hsep
  have tri := dist_triangle (g • x) (g • y) x
  rw [deck_dist,dist_comm x y] at tri
  have hy' := Metric.mem_ball.mp hy; have hgy' := Metric.mem_ball.mp hgy
  linarith [show t ≤ r from min_le_left _ _]

theorem invariant (C : Chart n) (g : isotropy C.center) (x : Coordinates n) :
    g.val • x ∈ C.domain ↔ x ∈ C.domain := by
  change dist (g.val • x) C.center < C.radius ↔ _
  have he := deck_dist g.val x C.center
  rw [show g.val • C.center = C.center from g.property] at he
  rw [he]; rfl

/-- The center stabilizer acts on the open cube. -/
instance (C : Chart n) : MulAction (isotropy C.center) C.domain where
  smul g z := ⟨g.val • z.val,(C.invariant g z.val).mpr z.property⟩
  one_smul z := Subtype.ext (one_smul (Deck n) z.val)
  mul_smul g h z := Subtype.ext (mul_smul g.val h.val z.val)

/-- The affine formulas are determined on any open cube, including at singular centers. -/
theorem eq_of_eqOn (C : Chart n) (g h : Deck n)
    (agree : Set.EqOn (fun z ↦ g • z) (fun z ↦ h • z) C.domain) : g = h := by
  obtain ⟨e,k,hg⟩ := deck_formula g
  obtain ⟨f,l,hh⟩ := deck_formula h
  have atCenter (i : Fin n) := congrFun (agree C.center_mem) i
  have eqp (i : Fin n) : e i = f i := by
    by_contra hne
    let z (j : Fin n) := C.center j + if j = e i then C.radius/2 else 0
    have hz : z ∈ C.domain := by
      apply (dist_pi_lt_iff C.positive).mpr
      intro j; by_cases hj : j = e i
      · simpa [z,hj,abs_of_pos C.positive] using half_lt_self C.positive
      · simpa [z,hj] using C.positive
    have h₁ := congrFun (agree hz) i
    change (g • z) i = (h • z) i at h₁
    rw [hg,hh] at h₁
    have h₂ := atCenter i
    change (g • C.center) i = (h • C.center) i at h₂
    rw [hg,hh] at h₂
    simp [z,Ne.symm hne] at h₁
    linarith [C.positive]
  apply Subtype.ext; apply Equiv.ext; intro z; funext i
  change (g • z) i = (h • z) i
  have hi := atCenter i
  change (g • C.center) i = (h • C.center) i at hi
  rw [hg,hh,eqp] at hi ⊢; linarith

instance (C : Chart n) : FaithfulSMul (isotropy C.center) C.domain where
  eq_of_smul_eq_smul {g h} he := by
    apply Subtype.ext; apply C.eq_of_eqOn g.val h.val
    intro z hz; exact congrArg Subtype.val (he (⟨z,hz⟩ : C.domain))

/-- The usual orbit setoid of the finite effective group acting on the open cube. -/
abbrev rel (C : Chart n) := MulAction.orbitRel (isotropy C.center) C.domain

theorem orbit_iff (C : Chart n) (p : ℝ≥0∞) (a b : C.domain) :
    C.rel a b ↔ project p a.val = project p b.val := by
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff,eq_comm (a := project p a.val),project_eq_iff]
  constructor
  · rintro ⟨g,h⟩; exact ⟨g.val,congrArg Subtype.val h⟩
  · rintro ⟨g,h⟩
    exact ⟨⟨g,C.slice g b.val b.property (h.symm ▸ a.property)⟩,Subtype.ext h⟩

/-- A chart induces the indicated homeomorphism from its stabilizer quotient onto
its open footprint in the chord space. -/
def uniformize (C : Chart n) (p : ℝ≥0∞) : Quotient C.rel ≃ₜ C.target p := by
  let f : C(C.domain, C.target p) := ⟨fun a ↦ ⟨project p a.val,a.val,a.property,rfl⟩,
    ((project_quotient n p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ho : IsOpenMap f := ((project_open p).domRestrict C.domain_open).codRestrict _
  have hs : Function.Surjective f := by
    rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
  have hk (a b : C.domain) : C.rel a b ↔ f a = f b :=
    (C.orbit_iff p a b).trans (Subtype.ext_iff (a1 := f a) (a2 := f b)).symm
  let e : Quotient C.rel ≃ₜ Quotient (Setoid.ker f) := Homeomorph.Quotient.congrRight hk
  exact e.trans ((ho.isQuotientMap f.continuous hs).homeomorph (f := f))

@[simp] theorem uniformize_mk (C : Chart n) (p : ℝ≥0∞) (a : C.domain) :
    (C.uniformize p (Quotient.mk _ a)).val = project p a.val := rfl

/-- Chart embeddings are restrictions of single affine transformations. -/
structure Change (C D : Chart n) where
  transform : Deck n
  mapsTo : Set.MapsTo (fun z ↦ transform • z) C.domain D.domain

namespace Change
variable {C D E : Chart n}

def toFun (f : Change C D) (z : C.domain) : D.domain := ⟨f.transform • z.val,f.mapsTo z.property⟩

theorem isOpenEmbedding (f : Change C D) : IsOpenEmbedding f.toFun := by
  let g := f.transform
  let homeo : Coordinates n ≃ₜ Coordinates n :=
    { g.val with continuous_toFun := deck_continuous g, continuous_invFun := deck_continuous g⁻¹ }
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (homeo.continuous.comp continuous_subtype_val).subtype_mk _
  · intro a b h; apply Subtype.ext; apply homeo.injective
    exact congrArg Subtype.val h
  · exact (homeo.isOpenMap.domRestrict C.domain_open).codRestrict _

theorem over_project (f : Change C D) (p : ℝ≥0∞) (a : C.domain) :
    project p (f.toFun a).val = project p a.val := project_invariant p _ _

theorem target_subset (f : Change C D) (p : ℝ≥0∞) : C.target p ⊆ D.target p := by
  rintro _ ⟨x,hx,rfl⟩; exact ⟨f.transform • x,f.mapsTo hx,project_invariant p _ _⟩

/-- Conjugation embeds the smaller chart group in the larger chart group. -/
theorem maps_isotropy (f : Change C D) :
    (isotropy C.center).map (MulAut.conj f.transform).toMonoidHom ≤ isotropy D.center := by
  rw [← isotropy_conjugate]
  intro h hh
  have hy := f.mapsTo C.center_mem
  apply D.slice h _ hy
  rwa [show h • (f.transform • C.center) = f.transform • C.center from hh]

/-- The lift intertwines the chart actions with the injection by conjugation. -/
theorem equivariant (f : Change C D) (h : isotropy C.center) (z : Coordinates n) :
    f.transform • (h.val • z) = (MulAut.conj f.transform h.val) • (f.transform • z) := by
  simp [MulAut.conj_apply,mul_smul]

def id (C : Chart n) : Change C C := ⟨1,fun _ h ↦ by simpa using h⟩

def comp (h : Change D E) (f : Change C D) : Change C E :=
  ⟨h.transform * f.transform,fun _ hz ↦ by simpa [mul_smul] using h.mapsTo (f.mapsTo hz)⟩

@[simp] theorem comp_apply (h : Change D E) (f : Change C D) (z : C.domain) :
    (h.comp f).toFun z = h.toFun (f.toFun z) := Subtype.ext (mul_smul _ _ _)

/-- Parallel chart embeddings differ by a single element of the target chart group. -/
theorem differ_by_isotropy (f h : Change C D) : ∃ a : isotropy D.center,
    ∀ z : Coordinates n, h.transform • z = a.val • (f.transform • z) := by
  let a := h.transform * f.transform⁻¹
  have act (z : Coordinates n) : a • (f.transform • z) = h.transform • z := by simp [a,mul_smul]
  refine ⟨⟨a,D.slice a _ (f.mapsTo C.center_mem) (by rw [act]; exact h.mapsTo C.center_mem)⟩,
    fun z ↦ (act z).symm⟩

end Change
end Chart

/-- The topological atlas axioms for a family of these finite affine slices. Each
chart already carries its quotient homeomorphism `Chart.uniformize`. Compatibility
is pointed: it works for every choice of lifts of the same chord in both charts. -/
structure IsAtlas (n : ℕ) (p : ℝ≥0∞) (family : Set (Chart n)) : Prop where
  covers : ∀ z : Chord n p, ∃ C ∈ family, z ∈ C.target p
  compatible : ∀ C ∈ family, ∀ D ∈ family, ∀ (a : C.domain) (b : D.domain),
    project p a.val = project p b.val → ∃ R ∈ family,
      ∃ (f : R.Change C) (h : R.Change D),
        f.transform • R.center = a.val ∧ h.transform • R.center = b.val

/-- All affine slices form a compatible open atlas in every finite dimension. -/
theorem chord_atlas (n : ℕ) (p : ℝ≥0∞) : IsAtlas n p Set.univ := by
  constructor
  · intro z; obtain ⟨x,rfl⟩ := (project_quotient n p).surjective z
    obtain ⟨C,hc,_⟩ := Chart.exists_inside x isOpen_univ (Set.mem_univ x)
    exact ⟨C,Set.mem_univ _,x,hc ▸ C.center_mem,rfl⟩
  · intro C _ D _ a b hab
    obtain ⟨g,hg⟩ := (project_eq_iff p _ _).mp hab
    let U := C.domain ∩ (fun z ↦ g • z) ⁻¹' D.domain
    have hU : IsOpen U := C.domain_open.inter (D.domain_open.preimage (deck_continuous g))
    have hb : g • a.val ∈ D.domain := hg.symm ▸ b.property
    obtain ⟨R,hR,hsub⟩ := Chart.exists_inside a.val hU ⟨a.property,hb⟩
    refine ⟨R,Set.mem_univ _,⟨1,fun _ ht ↦ by simpa using (hsub ht).1⟩,
      ⟨g,fun _ ht ↦ (hsub ht).2⟩,?_,?_⟩
    · exact (one_smul _ R.center).trans hR
    · exact (congrArg (fun z ↦ g • z) hR).trans hg

end
end Musiclib.Math.Geometry.VoiceLeading.Atlas
